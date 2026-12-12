import CannasHarness.Chapter28FiniteRadiusAxisParity
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff BigOperators
namespace CannasHarness.Chapter28FiniteSquaredRadiusDerivativeModel
open CannasHarness.Chapter28FiniteSquaredRadiusBox
open CannasHarness.Chapter28FiniteRadiusAxisGeometry
open CannasHarness.Chapter28FiniteRadiusAxisDivision
open CannasHarness.Chapter28FiniteRadiusAxisParity

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
local notation "Y" => RadiusProduct ι X

def radiusBoxHorizontal (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    RadiusProduct ι X →L[ℝ] RadiusProduct ι X :=
  (ContinuousLinearMap.fst ℝ X (ι→ℝ)).prod 0

omit [Fintype ι] [DecidableEq ι] in
theorem radiusBoxHorizontal_apply (v : Y) :
    radiusBoxHorizontal X v=(v.1,0) := rfl

/-- Literal decomposition in horizontal and all individual coordinate
directions, including the degenerate empty-coordinate case. -/
theorem radiusBox_decompose (v : Y) :
    v=(v.1,0)+∑ i : ι,v.2 i • boxAxisVector X i := by
  apply Prod.ext
  · have h :
        (∑ i : ι,v.2 i • boxAxisVector X i).1=∑ i : ι,(v.2 i • boxAxisVector X i).1 :=
      map_sum (ContinuousLinearMap.fst ℝ X (ι→ℝ)) _ _
    have h1 (i : ι) : (v.2 i • boxAxisVector X i).1=0 := smul_zero _
    change v.1=v.1+(∑ i : ι,v.2 i • boxAxisVector X i).1
    simp only [h,h1,Finset.sum_const_zero,add_zero]
  · have h :
        (∑ i : ι,v.2 i • boxAxisVector X i).2=∑ i : ι,(v.2 i • boxAxisVector X i).2 :=
      map_sum (ContinuousLinearMap.snd ℝ X (ι→ℝ)) _ _
    have h1 (i : ι) : (v.2 i • boxAxisVector X i).2=Pi.single i (v.2 i) := by
      change v.2 i • (Pi.single i (1:ℝ) : ι→ℝ)=Pi.single i (v.2 i)
      rw [←Pi.single_smul,smul_eq_mul,mul_one]
    change v.2=0+(∑ i : ι,v.2 i • boxAxisVector X i).2
    rw [zero_add,h]
    simp only [h1,LinearMap.sum_single_apply]

/-- Actual smooth derivative model on signed radii. Each transverse
coefficient is the genuine divided derivative in its own coordinate,
with all other coordinates still joint parameters. -/
def finiteBoxDerivativeModel (f : Y→V) (z : Y) : Y→L[ℝ] V :=
  (fderiv ℝ f z).comp (radiusBoxHorizontal X)+∑ i : ι,
    (boxAxisEval X i).smulRight ((1/2:ℝ)•finiteAxisAverage (boxAxisDerivative f i) i z)

omit [CompleteSpace V] in
theorem finiteBoxDerivativeModel_apply (f : Y→V) (z v : Y) :
    finiteBoxDerivativeModel f z v=fderiv ℝ f z (v.1,0)+∑ i : ι,
      v.2 i • ((1/2:ℝ)•finiteAxisAverage (boxAxisDerivative f i) i z) := by
  simp only [finiteBoxDerivativeModel,add_apply,ContinuousLinearMap.comp_apply,
    radiusBoxHorizontal_apply,sum_apply,ContinuousLinearMap.smulRight_apply,boxAxisEval_apply]

variable (f : RadiusProduct ι X → V) (U : Set X) (hU : IsOpen U) (r : ℝ)
  (hf : ContDiffOn ℝ ∞ f (finiteSignedRadiusBox (ι:=ι) U r))
local notation "W" => finiteSignedRadiusBox (ι:=ι) U r
local notation "T" => boxAxisDerivative f
local notation "A" => finiteBoxDerivativeModel f

include hU hf in
theorem finiteBoxDerivativeModel_contDiffOn : ContDiffOn ℝ ∞ A W := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f) W :=
    hf.fderiv_of_isOpen (finiteSignedRadiusBox_isOpen (ι:=ι) U hU r) (by simp)
  have hSum : ContDiffOn ℝ ∞ (fun z : Y ↦ ∑ i : ι,
      (boxAxisEval X i).smulRight ((1/2:ℝ)•finiteAxisAverage (T i) i z)) W := by
    apply ContDiffOn.sum
    intro i _
    have hQ := finiteAxisAverage_contDiffOn (T i) U hU r
      (boxAxisDerivative_contDiffOn f U hU r hf i) i
    exact ((ContinuousLinearMap.smulRightL ℝ Y V (boxAxisEval X i)).contDiff).comp_contDiffOn
      (contDiffOn_const.smul hQ)
  exact (hD.clm_comp contDiffOn_const).add hSum

variable (hEven : ∀(j : ι) (z : RadiusProduct ι X), z∈finiteSignedRadiusBox U r → f (radiusBoxFlip X j z)=f z)

omit [CompleteSpace V] in
include hU hf hEven in
theorem finiteBoxDerivativeModel_even (j : ι) (z : Y) (hz : z∈W) :
    A (radiusBoxFlip X j z)=A z := by
  apply ContinuousLinearMap.ext
  intro v
  rw [finiteBoxDerivativeModel_apply,finiteBoxDerivativeModel_apply]
  have he := fderiv_radiusBoxFlip_mul f U hU r hf j (1:ℝ)
    (fun w hw↦by rw [one_smul];exact hEven j w hw) z hz
  have hH := congrArg (fun L : Y→L[ℝ]V↦L (v.1,0)) he
  change fderiv ℝ f (radiusBoxFlip X j z) (radiusBoxFlip X j (v.1,0))=
    (1:ℝ)•fderiv ℝ f z (v.1,0) at hH
  rw [radiusBoxFlip_horizontal,one_smul] at hH
  rw [hH]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hEq := finiteAxisAverage_even_of_character (T i) U hU r
    (boxAxisDerivative_contDiffOn f U hU r hf i) i
    (boxAxisDerivative_parity_of_even f U hU r hf hEven i) j z hz
  rw [hEq]
end CannasHarness.Chapter28FiniteSquaredRadiusDerivativeModel
