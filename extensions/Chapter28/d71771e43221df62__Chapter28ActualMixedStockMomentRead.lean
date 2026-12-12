import CannasHarness.Chapter28ActualMixedStockMeridian

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualStockAffineOverlapSelectedAxis
open CannasHarness.Chapter28ActualStockFreeMomentCalibration
open CannasHarness.Chapter28ActualStockGaugeAttainedMoment
open CannasHarness.Chapter28ActualNamedJointSquaredRadius
open CannasHarness.Chapter28ActualMixedStockMeridian

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
local notation "Dɢ" => CircleProductModel N
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "G" => (N→Circle)
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "Y" => ActualMixedMomentCoordinates J
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)

omit [Fintype I] [Fintype J] [DecidableEq I] in
def actualStockActivePhysicalDeficit (R:Basis (I⊕J) ℝ (N→ℝ)) (c ν:V) (i:I) : ℝ :=
  c (actualStockPeriodExponentialJet (R (Sum.inl i)))-
    ν (actualStockPeriodExponentialJet (R (Sum.inl i)))

omit [Fintype I] [Fintype J] in
/-- The original covector in actual absolute free coordinates
and active deficits, reindexed ONLY by the chosen genuine
collapsed and uncollapsed labels. -/
def actualStockMixedMomentEncode (S:Finset I) (R:Basis (I⊕J) ℝ (N→ℝ)) (c ν:V) : Y S :=
  ((actualStockFreeMomentRead R ν,fun j↦actualStockActivePhysicalDeficit R c ν j.val),
    fun i↦actualStockActivePhysicalDeficit R c ν i.val)

/-- The true affine inverse in the same native period basis.
The free values are absolute, so their original center is
subtracted before reconstructing the covector. -/
def actualStockMixedMomentRead (S:Finset I) (R:Basis (I⊕J) ℝ (N→ℝ)) (c:V) (x:Y S) : V :=
  actualBookMarkedNativeMomentRead R c (x.1.1-actualStockFreeMomentRead R c)
    (fun i↦-actualStockMixedDeficit S x i)

omit [Fintype I] [Fintype J] [DecidableEq I] in
theorem actualStockMixedMomentEncode_continuous (S:Finset I) (R:Basis (I⊕J) ℝ (N→ℝ)) (c:V) :
    Continuous (actualStockMixedMomentEncode S R c) := by
  have h (i:I) : Continuous (fun ν:V↦actualStockActivePhysicalDeficit R c ν i) :=
    continuous_const.sub (ContinuousLinearMap.apply ℝ ℝ (actualStockPeriodExponentialJet (R (Sum.inl i)))).continuous
  exact ((actualStockFreeMomentRead R).continuous.prodMk (continuous_pi (fun j:ActualUncollapsedIndex S↦h j.val))).prodMk
    (continuous_pi (fun i:ActualCollapsedIndex S↦h i.val))

omit [Fintype I] [Fintype J] in
theorem actualStockMixedDeficit_encode (S:Finset I) (R:Basis (I⊕J) ℝ (N→ℝ)) (c ν:V) (i:I) :
    actualStockMixedDeficit S (actualStockMixedMomentEncode S R c ν) i=
      actualStockActivePhysicalDeficit R c ν i := by
  by_cases h:i∈S <;> simp [actualStockMixedDeficit,actualStockMixedMomentEncode,h]

omit [Fintype I] [Fintype J] in
theorem actualStockMixedMomentRead_free (S:Finset I) (R:Basis (I⊕J) ℝ (N→ℝ)) (c:V) (x:Y S) :
    actualStockFreeMomentRead R (actualStockMixedMomentRead S R c x)=x.1.1 := by
  funext j
  rw [actualStockFreeMomentRead_apply,actualStockMixedMomentRead,
    ←actualBookMarkedNativeBasis_apply R (Sum.inr j),actualBookMarkedNativeMomentRead_apply_basis]
  change c (actualBookMarkedNativeBasis R (Sum.inr j))+ (x.1.1 j-actualStockFreeMomentRead R c j)=x.1.1 j
  rw [actualStockFreeMomentRead_apply,actualBookMarkedNativeBasis_apply]
  ring

omit [Fintype I] [Fintype J] in
theorem actualStockMixedMomentRead_active (S:Finset I) (R:Basis (I⊕J) ℝ (N→ℝ)) (c:V) (x:Y S) (i:I) :
    actualStockActivePhysicalDeficit R c (actualStockMixedMomentRead S R c x) i=
      actualStockMixedDeficit S x i := by
  rw [actualStockActivePhysicalDeficit,actualStockMixedMomentRead,
    ←actualBookMarkedNativeBasis_apply R (Sum.inl i),actualBookMarkedNativeMomentRead_apply_basis]
  change c (actualBookMarkedNativeBasis R (Sum.inl i))-
    (c (actualBookMarkedNativeBasis R (Sum.inl i)) + -(actualStockMixedDeficit S x i))=_
  ring

omit [Fintype I] [Fintype J] in
theorem actualStockMixedMomentEncode_read (S:Finset I) (R:Basis (I⊕J) ℝ (N→ℝ)) (c:V) (x:Y S) :
    actualStockMixedMomentEncode S R c (actualStockMixedMomentRead S R c x)=x := by
  refine Prod.ext (Prod.ext (actualStockMixedMomentRead_free S R c x) (funext ?_)) (funext ?_)
  · intro j
    change actualStockActivePhysicalDeficit R c (actualStockMixedMomentRead S R c x) j.val=x.1.2 j
    rw [actualStockMixedMomentRead_active,actualStockMixedDeficit,dif_neg j.property]
  · intro i
    change actualStockActivePhysicalDeficit R c (actualStockMixedMomentRead S R c x) i.val=x.2 i
    rw [actualStockMixedMomentRead_active,actualStockMixedDeficit,dif_pos i.property]

omit [Fintype I] [Fintype J] in
theorem actualStockMixedMomentRead_encode (S:Finset I) (R:Basis (I⊕J) ℝ (N→ℝ)) (c ν:V) :
    actualStockMixedMomentRead S R c (actualStockMixedMomentEncode S R c ν)=ν := by
  symm
  apply actualBookMarkedNativeMomentRead_unique
  · intro i
    rw [actualStockMixedDeficit_encode,actualStockActivePhysicalDeficit,actualBookMarkedNativeBasis_apply]
    ring
  · intro j
    change ν (actualBookMarkedNativeBasis R (Sum.inr j))=c (actualBookMarkedNativeBasis R (Sum.inr j))+
      (actualStockFreeMomentRead R ν j-actualStockFreeMomentRead R c j)
    rw [actualBookMarkedNativeBasis_apply,actualStockFreeMomentRead_apply,actualStockFreeMomentRead_apply]
    ring

omit [Fintype I] [Fintype J] in
theorem actualStockMixedLift_rootEncode (S:Finset I) (R:Basis (I⊕J) ℝ (N→ℝ)) (c ν:V) :
    actualStockMixedLift S (actualJointRootRead (actualStockMixedMomentEncode S R c ν))=
      actualStockMomentMeridian R c ν := by
  funext i
  by_cases hi:i∈S <;> simp [actualStockMixedLift,actualJointRootRead,actualStockMixedMomentEncode,
    actualStockActivePhysicalDeficit,actualStockMomentMeridian,hi]

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]

omit [DecidableEq I] in
/-- In these exact affine dual coordinates the original physical
moment reads the calibrated free variable and every actual
squared radius, with no substitute Euclidean-moment assumption. -/
theorem actualStockMixedMomentEncode_original
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (B:Basis (I⊕J) ℤ (N→ℤ))
    (R:Basis (I⊕J) ℝ (N→ℝ)) (H:Subgroup G) (χ:H≃*C)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (S:Finset I) (x:X) (hx:x∈A.nativeChart.source) :
    let c := μ (A.nativeChart (1,0))
    let s := actualStockFreeMomentCalibration R c A.coframe A.tail A.tail_smooth
    actualStockMixedMomentEncode S R c (μ (A.nativeChart x))=
      (((s x).2.1,fun j:ActualUncollapsedIndex S↦‖x.2.2 j.val‖^2),
        fun j:ActualCollapsedIndex S↦‖x.2.2 j.val‖^2) := by
  intro c s
  have hF := actualStockFreeMomentCalibration_eq_original ψ μ B R H χ A x hx
  have hQ (i:I) : actualStockActivePhysicalDeficit R c (μ (A.nativeChart x)) i=‖x.2.2 i‖^2 := by
    let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
    have hE : μ (A.nativeChart x) ξ=c ξ-‖x.2.2 i‖^2 :=
      actualStockAffineChart_selectedMoment ψ μ B R H χ A i x hx
    change c ξ-μ (A.nativeChart x) ξ=_
    linarith only [hE]
  exact Prod.ext (Prod.ext hF.symm (funext fun j↦hQ j.val)) (funext fun j↦hQ j.val)

#print axioms actualStockMixedMomentEncode_continuous
#print axioms actualStockMixedMomentEncode_read
#print axioms actualStockMixedMomentRead_encode
#print axioms actualStockMixedLift_rootEncode
#print axioms actualStockMixedMomentEncode_original
end CannasHarness.Chapter28ActualMixedStockMomentRead
