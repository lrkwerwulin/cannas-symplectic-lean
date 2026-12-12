import CannasHarness.Chapter28ActualStockComparisonMomentMatching
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4500000
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace RawActualStockComparedMoment
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockComparisonMomentMatching

abbrev K := Fin 1
abbrev T := K→Circle
abbrev V := K→ℝ
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IV" => 𝓘(ℝ,V)
local notation "IT" => 𝓘(ℝ,CircleProductModel K)
local instance rawTrivialTorus : MulAction T ℝ where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

def rawTranslate (x : ℝ) : ℝ := x+2
def rawHeight (_ : ℝ) : V := fun _↦3

/-- Literal period-one action jet on an actual one-dimensional carrier.
The torus action here is trivial; this calibration does not claim
an effective action or a nondegenerate two-form in dimension one. -/
theorem raw_generator_zero (x : ℝ) (r : V) :
    actualStockPeriodGenerator (K:=K) (E:=ℝ) x r=0 := by
  change (mfderiv IV IR (fun _ : V↦x) 0 : V→L[ℝ]ℝ) r=0
  simp

/-- Actual nonidentity translation and a genuine nonzero marked
moment value agree on the entire true carrier once the common
value and the actual differential data are provided. -/
theorem raw_normalized_translated_marked_moment :
    rawHeight ∘ rawTranslate=rawHeight := by
  let Ω : Form ℝ ℝ 2 := fun _↦0
  have hMove : ContMDiff IR IR ∞ rawTranslate := (contDiff_id.add contDiff_const).contMDiff
  have hAct : letI := standardCircleProductChartedSpace K
      ContMDiff ((IT).prod IR) IR ∞ (fun x : T×ℝ↦x.1•x.2) := by
    letI := standardCircleProductChartedSpace K
    exact contMDiff_snd
  have hMom : ContMDiff IR IV ∞ rawHeight := contMDiff_const
  have hForm (x : ℝ) : Form.pullback rawTranslate Ω x=Ω x := by
    apply ContinuousAlternatingMap.ext
    intro _v
    rfl
  have hH (r : V) (x w : ℝ) :
      mfderiv IR IR (fun z↦cornerDot (rawHeight z) r) x w=
        Ω x ![actualStockPeriodGenerator (K:=K) (E:=ℝ) x r,w] := by
    change (mfderiv IR IR (fun _ : ℝ↦cornerDot (fun _ : K↦3) r) x : ℝ→L[ℝ]ℝ) w=0
    simp
  exact actualStockComparisonMoment_eq_of_base rawTranslate hMove hAct (fun _ _↦rfl)
    Ω Ω rawHeight rawHeight hMom hMom hForm hH hH 0 rfl

end RawActualStockComparedMoment

#print axioms CannasHarness.Chapter28NativeChartDifferentialConstancy.actualNativeLocallyConstant_of_mfderiv_zero
#print axioms CannasHarness.Chapter28NativeChartDifferentialConstancy.actualNative_eq_of_mfderiv_eq_at_base
#print axioms CannasHarness.Chapter28ActualStockComparisonMomentMatching.actualStockComparisonGenerator_natural
#print axioms CannasHarness.Chapter28ActualStockComparisonMomentMatching.actualStockPairing_contDiff
#print axioms CannasHarness.Chapter28ActualStockComparisonMomentMatching.actualStockComparisonMomentScalar_mfderiv
#print axioms CannasHarness.Chapter28ActualStockComparisonMomentMatching.actualStockComparisonMoment_eq_of_base
#print axioms RawActualStockComparedMoment.raw_generator_zero
#print axioms RawActualStockComparedMoment.raw_normalized_translated_marked_moment
