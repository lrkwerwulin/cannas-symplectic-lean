import CannasHarness.Chapter28ActualStockSelectedAxisParameters
import CannasHarness.Chapter28ActualTwoSquaredRadiusPhase

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockTwoAxisParameters
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockAffineOverlapSelectedAxis
open CannasHarness.Chapter28ActualStockSelectedAxisParameters
open CannasHarness.Chapter28ActualTwoSquaredRadiusPhase

abbrev StockTwoOtherIndex {I:Type} (i j:I) (h:j≠i) :=
  { k : { k:I // k≠i } // k≠⟨j,h⟩ }

abbrev StockTwoAxisParameters (J:Type) {I:Type} (i j:I) (h:j≠i) :=
  CircleProductModel J × ((J→ℝ) × (StockTwoOtherIndex i j h→Complex))

variable {I J:Type} [Fintype I] [Fintype J] [DecidableEq I]
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "P₁" => StockSelectedAxisParameters J
local notation "P₂" => StockTwoAxisParameters J
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)

/-- Insert the second selected coordinate among the parameters of
the first. The two specified original weights, not a chosen
coordinate of each abstract factor, are recovered below. -/
def actualStockTwoToOneInput (i j:I) (h:j≠i) (x:TwoComplexParameters (P₂ i j h)) :
    P₁ i × Complex :=
  ((x.1.1.1,x.1.1.2.1,actualStockSelectedAxisJoin (⟨j,h⟩:{k:I // k≠i}) (x.1.1.2.2,x.1.2)),x.2)

def actualStockTwoAxisRead (i j:I) (h:j≠i) (l:L) (x:X) : P₂ i j h :=
  let p := actualStockAxisParameterRead i l x
  (p.1,p.2.1,fun k↦p.2.2 k.val)

def actualStockTwoAxisInsert (i j:I) (h:j≠i) (l:L) (x:TwoComplexParameters (P₂ i j h)) : X :=
  actualStockNativeAxisInsert i l (actualStockTwoToOneInput i j h x)

def actualStockTwoAxisInput (i j:I) (h:j≠i) (l:L) : Set (TwoComplexParameters (P₂ i j h)) :=
  actualStockTwoToOneInput i j h ⁻¹' actualStockNativeAxisInput i l

omit [Fintype I] in
theorem actualStockTwoAxisInsert_read_first (i j:I) (h:j≠i) (l:L)
    (x:TwoComplexParameters (P₂ i j h)) :
    (actualStockTwoAxisInsert i j h l x).2.2 i=x.2 :=
  actualStockNativeAxisInsert_read i l _

omit [Fintype I] in
theorem actualStockTwoAxisInsert_read_second (i j:I) (h:j≠i) (l:L)
    (x:TwoComplexParameters (P₂ i j h)) :
    (actualStockTwoAxisInsert i j h l x).2.2 j=x.1.2 := by
  let a := actualStockSelectedAxisJoin (⟨j,h⟩:{k:I // k≠i}) (x.1.1.2.2,x.1.2)
  change actualStockSelectedAxisJoin i (a,x.2) j=x.1.2
  rw [actualStockSelectedAxisJoin_other h]
  exact actualStockSelectedAxisJoin_selected (⟨j,h⟩:{k:I // k≠i}) _ _

omit [Fintype I] in
theorem actualStockTwoAxisInsert_read_other (i j:I) (h:j≠i) (l:L)
    (x:TwoComplexParameters (P₂ i j h)) {k:I} (hi:k≠i) (hj:k≠j) :
    (actualStockTwoAxisInsert i j h l x).2.2 k=x.1.1.2.2 ⟨⟨k,hi⟩,fun e↦hj (congrArg Subtype.val e)⟩ := by
  let a := actualStockSelectedAxisJoin (⟨j,h⟩:{k:I // k≠i}) (x.1.1.2.2,x.1.2)
  change actualStockSelectedAxisJoin i (a,x.2) k=_
  rw [actualStockSelectedAxisJoin_other hi]
  exact actualStockSelectedAxisJoin_other (fun e↦hj (congrArg Subtype.val e)) _ _

omit [Fintype I] in
theorem actualStockTwoAxisInsert_recovers (i j:I) (h:j≠i) (x:X) :
    actualStockTwoAxisInsert i j h x.1 ((actualStockTwoAxisRead i j h x.1 x,x.2.2 j),x.2.2 i)=x := by
  refine Prod.ext ?_ ?_
  · exact (actualStockAxisAngleChart x.1).left_inv (mem_chart_source D x.1)
  · refine Prod.ext ?_ ?_
    · rfl
    · funext k
      by_cases hi:k=i
      · subst k
        exact actualStockTwoAxisInsert_read_first i j h x.1 _
      · by_cases hj:k=j
        · subst k
          exact actualStockTwoAxisInsert_read_second i j h x.1 _
        · exact actualStockTwoAxisInsert_read_other i j h x.1 _ hi hj

omit [Fintype I] in
theorem actualStockTwoAxisInsert_rotate_first (i j:I) (h:j≠i) (l:L) (a:Circle)
    (x:TwoComplexParameters (P₂ i j h)) :
    actualStockTwoAxisInsert i j h l (actualTwoFirstRotation a x)=
      actualStockSingleRotate i a (actualStockTwoAxisInsert i j h l x) :=
  actualStockNativeAxisInsert_rotate i l a (actualStockTwoToOneInput i j h x)

omit [Fintype I] in
theorem actualStockTwoAxisInsert_rotate_second (i j:I) (h:j≠i) (l:L) (a:Circle)
    (x:TwoComplexParameters (P₂ i j h)) :
    actualStockTwoAxisInsert i j h l (actualTwoSecondRotation a x)=
      actualStockSingleRotate j a (actualStockTwoAxisInsert i j h l x) := by
  refine Prod.ext ?_ ?_
  · rfl
  · refine Prod.ext ?_ ?_
    · rfl
    · funext k
      by_cases hi:k=i
      · subst k
        rw [actualStockSingleRotate_other (Ne.symm h) a (actualStockTwoAxisInsert i j h l x),
          actualStockTwoAxisInsert_read_first,actualStockTwoAxisInsert_read_first]
        rfl
      · by_cases hj:k=j
        · subst k
          rw [actualStockSingleRotate_read,actualStockTwoAxisInsert_read_second,actualStockTwoAxisInsert_read_second]
          rfl
        · rw [actualStockSingleRotate_other hj a (actualStockTwoAxisInsert i j h l x),
            actualStockTwoAxisInsert_read_other i j h l _ hi hj,
            actualStockTwoAxisInsert_read_other i j h l _ hi hj]
          rfl

theorem actualStockTwoToOneInput_smooth (i j:I) (h:j≠i) :
    ContDiff ℝ ∞ (actualStockTwoToOneInput (J:=J) i j h) := by
  let E := TwoComplexParameters (P₂ i j h)
  have hD : ContDiff ℝ ∞ (fun x:E↦x.1.1.1) := by fun_prop
  have hF : ContDiff ℝ ∞ (fun x:E↦x.1.1.2.1) := by fun_prop
  have hR : ContDiff ℝ ∞ (fun x:E↦(x.1.1.2.2,x.1.2)) := by fun_prop
  have hJ := (actualStockSelectedAxisJoin (⟨j,h⟩:{k:I // k≠i})).contDiff.comp hR
  exact (hD.prodMk (hF.prodMk hJ)).prodMk contDiff_snd

theorem actualStockTwoAxisInput_open (i j:I) (h:j≠i) (l:L) :
    IsOpen (actualStockTwoAxisInput i j h l) :=
  (actualStockNativeAxisInput_open i l).preimage (actualStockTwoToOneInput_smooth i j h).continuous

omit [Fintype I] in
theorem actualStockTwoAxisInput_center (i j:I) (h:j≠i) (x:X) (z₁ z₂:Complex) :
    ((actualStockTwoAxisRead i j h x.1 x,z₂),z₁)∈actualStockTwoAxisInput i j h x.1 :=
  (actualStockAxisAngleChart x.1).map_source (mem_chart_source D x.1)

theorem actualStockTwoAxisInsert_smoothOn (i j:I) (h:j≠i) (l:L) :
    ContMDiffOn 𝓘(ℝ,TwoComplexParameters (P₂ i j h)) Iₓ ∞ (actualStockTwoAxisInsert i j h l)
      (actualStockTwoAxisInput i j h l) :=
  (actualStockNativeAxisInsert_smoothOn i l).comp (actualStockTwoToOneInput_smooth i j h).contMDiff.contMDiffOn
    (fun _ hx↦hx)

#print axioms actualStockTwoAxisInsert_recovers
#print axioms actualStockTwoAxisInsert_rotate_first
#print axioms actualStockTwoAxisInsert_rotate_second
#print axioms actualStockTwoAxisInsert_smoothOn
end CannasHarness.Chapter28ActualStockTwoAxisParameters
