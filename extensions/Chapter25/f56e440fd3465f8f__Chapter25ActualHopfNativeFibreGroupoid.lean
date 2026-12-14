import CannasHarness.Chapter25ActualHopfNativeFibreProduct

/-! The actual gauge relation of the original round Hopf projection has
its literal pair-groupoid operations. Identity and reversal are smooth
for the already constructed manifold of actual equal-projection pairs.
The phase of an actual composition is multiplication in the original
radian structure group, in the order of successive original rotations. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeFibreGroupoid
open Set Function
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter24WeightedActualProjectivization (circleLevelAction)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeFibreDivision
open CannasHarness.Chapter25ActualHopfNativeFibreProduct

attribute [local instance] hopfS3ChartedSpace actualHopfRadianGroupChartedSpace
  actualHopfFibrePairChartedSpace
local notation "IT" => 𝓘(ℝ,X3)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IJ" => ModelWithCorners.prod IT IR
local notation "A" => ActualHopfFibrePair

def actualHopfArrowSource (a : A) : HopfS3 := a.val.1
def actualHopfArrowTarget (a : A) : HopfS3 := a.val.2
def actualHopfArrowPhase (a : A) : RadianGroup := actualHopfDivision a.val

theorem actualHopfArrowSource_contMDiff :
    ContMDiff IJ IT ∞ actualHopfArrowSource :=
  contMDiff_fst.comp actualHopfFibrePair_val_contMDiff

theorem actualHopfArrowTarget_contMDiff :
    ContMDiff IJ IT ∞ actualHopfArrowTarget :=
  contMDiff_snd.comp actualHopfFibrePair_val_contMDiff

theorem actualHopfArrowPhase_contMDiff :
    ContMDiff IJ IR ∞ actualHopfArrowPhase :=
  actualHopfDivision_contMDiffOn_open.comp_contMDiff actualHopfFibrePair_val_contMDiff
    (fun a => actualHopfSameFibre_subset_divisionOpen a.property)

theorem actualHopfArrowPhase_sends (a : A) :
    rotate (actualHopfArrowPhase a) (actualHopfArrowSource a) = actualHopfArrowTarget a :=
  (actualHopfDivision_sends_and_unique a.val a.property).1

theorem actualHopfArrowPhase_eq_iff (a : A) (g : RadianGroup) :
    g = actualHopfArrowPhase a ↔ rotate g (actualHopfArrowSource a) = actualHopfArrowTarget a :=
  ⟨fun e => e ▸ actualHopfArrowPhase_sends a,
    (actualHopfDivision_sends_and_unique a.val a.property).2 g⟩

def actualHopfArrowId (z : HopfS3) : A := ⟨(z,z),rfl⟩

def actualHopfArrowInv (a : A) : A := ⟨(actualHopfArrowTarget a,actualHopfArrowSource a),a.property.symm⟩

/-- First follow a, then b. All three entries really lie in the same
original fibre; the middle endpoints must be the identical point. -/
def actualHopfArrowComp (a b : A) (h : actualHopfArrowTarget a = actualHopfArrowSource b) : A :=
  ⟨(actualHopfArrowSource a,actualHopfArrowTarget b),a.property.trans
    ((congrArg actualHopfRound h).trans b.property)⟩

abbrev ActualHopfComposable :=
  {ab : A × A // actualHopfArrowTarget ab.1 = actualHopfArrowSource ab.2}

def actualHopfArrowCompose (ab : ActualHopfComposable) : A :=
  actualHopfArrowComp ab.val.1 ab.val.2 ab.property

theorem actualHopfArrowId_contMDiff : ContMDiff IT IJ ∞ actualHopfArrowId :=
  (actualHopfFibrePair_contMDiff_iff IT actualHopfArrowId).2 ⟨contMDiff_id,contMDiff_id⟩

theorem actualHopfArrowInv_contMDiff : ContMDiff IJ IJ ∞ actualHopfArrowInv :=
  (actualHopfFibrePair_contMDiff_iff IJ actualHopfArrowInv).2
    ⟨actualHopfArrowTarget_contMDiff,actualHopfArrowSource_contMDiff⟩

theorem actualHopfArrowComp_leftId (a : A) :
    actualHopfArrowComp (actualHopfArrowId (actualHopfArrowSource a)) a rfl = a := by
  apply Subtype.ext
  exact Prod.eta a.val

theorem actualHopfArrowComp_rightId (a : A) :
    actualHopfArrowComp a (actualHopfArrowId (actualHopfArrowTarget a)) rfl = a := by
  apply Subtype.ext
  exact Prod.eta a.val

theorem actualHopfArrowInv_involutive (a : A) :
    actualHopfArrowInv (actualHopfArrowInv a) = a := by
  apply Subtype.ext
  exact Prod.eta a.val

theorem actualHopfArrowComp_inv_left (a : A) :
    actualHopfArrowComp (actualHopfArrowInv a) a rfl =
      actualHopfArrowId (actualHopfArrowTarget a) := rfl

theorem actualHopfArrowComp_inv_right (a : A) :
    actualHopfArrowComp a (actualHopfArrowInv a) rfl =
      actualHopfArrowId (actualHopfArrowSource a) := rfl

theorem actualHopfArrowComp_assoc (a b c : A)
    (hab : actualHopfArrowTarget a = actualHopfArrowSource b)
    (hbc : actualHopfArrowTarget b = actualHopfArrowSource c) :
    actualHopfArrowComp (actualHopfArrowComp a b hab) c hbc =
      actualHopfArrowComp a (actualHopfArrowComp b c hbc) hab := rfl

private theorem actualHopfGroupoid_rotate_one (z : HopfS3) : rotate 1 z = z := by
  letI := circleLevelAction unitWeights unitLevel
  exact one_smul RadianGroup z

private theorem actualHopfGroupoid_rotate_mul (g h : RadianGroup) (z : HopfS3) :
    rotate (g*h) z = rotate g (rotate h z) := by
  letI := circleLevelAction unitWeights unitLevel
  exact mul_smul g h z

theorem actualHopfArrowPhase_id (z : HopfS3) : actualHopfArrowPhase (actualHopfArrowId z) = 1 := by
  symm
  exact (actualHopfArrowPhase_eq_iff (actualHopfArrowId z) 1).2 (actualHopfGroupoid_rotate_one z)

theorem actualHopfArrowPhase_inv (a : A) :
    actualHopfArrowPhase (actualHopfArrowInv a) = (actualHopfArrowPhase a)⁻¹ := by
  symm
  apply (actualHopfArrowPhase_eq_iff (actualHopfArrowInv a) _).2
  change rotate (actualHopfArrowPhase a)⁻¹ (actualHopfArrowTarget a) = actualHopfArrowSource a
  rw [← actualHopfArrowPhase_sends a,← actualHopfGroupoid_rotate_mul,inv_mul_cancel]
  exact actualHopfGroupoid_rotate_one _

/-- This is the actual phase law on composable arrows, not an equation
with a chosen logarithm or only within one of the two cap charts. -/
theorem actualHopfArrowPhase_comp (ab : ActualHopfComposable) :
    actualHopfArrowPhase (actualHopfArrowCompose ab) =
      actualHopfArrowPhase ab.val.2 * actualHopfArrowPhase ab.val.1 := by
  symm
  apply (actualHopfArrowPhase_eq_iff (actualHopfArrowCompose ab) _).2
  change rotate (actualHopfArrowPhase ab.val.2 * actualHopfArrowPhase ab.val.1)
      (actualHopfArrowSource ab.val.1) = actualHopfArrowTarget ab.val.2
  rw [actualHopfGroupoid_rotate_mul,actualHopfArrowPhase_sends ab.val.1,ab.property,
    actualHopfArrowPhase_sends ab.val.2]

#print axioms actualHopfArrowPhase_contMDiff
#print axioms actualHopfArrowId_contMDiff
#print axioms actualHopfArrowInv_contMDiff
#print axioms actualHopfArrowComp_leftId
#print axioms actualHopfArrowComp_rightId
#print axioms actualHopfArrowInv_involutive
#print axioms actualHopfArrowComp_assoc
#print axioms actualHopfArrowComp_inv_left
#print axioms actualHopfArrowComp_inv_right
#print axioms actualHopfArrowPhase_id
#print axioms actualHopfArrowPhase_inv
#print axioms actualHopfArrowPhase_comp
end CannasHarness.Chapter25ActualHopfNativeFibreGroupoid
