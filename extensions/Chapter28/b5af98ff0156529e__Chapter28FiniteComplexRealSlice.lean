import CannasHarness.Chapter28FiniteSquaredRadiusAllOrders
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff
namespace CannasHarness.Chapter28FiniteComplexRealSlice
open CannasHarness.Chapter28FiniteSquaredRadiusBox
open CannasHarness.Chapter28FiniteRadiusAxisGeometry
open CannasHarness.Chapter28FiniteRadiusAxisDivision
open CannasHarness.Chapter28FiniteRadiusAxisParity
open CannasHarness.Chapter28FiniteSquaredRadiusDerivative
open CannasHarness.Chapter28FiniteSquaredRadiusAllOrders

variable {ι X : Type}

abbrev ComplexRadiusProduct (ι X : Type) := X × (ι → ℂ)

def finiteComplexDiskBox (U : Set X) (r : ℝ) : Set (ComplexRadiusProduct ι X) :=
  U ×ˢ Set.pi univ (fun _ : ι ↦ {z : ℂ | ‖z‖<r})

def finiteCircleRotate (t : ι→Circle) (v : ι→ℂ) : ι→ℂ := fun i ↦ (t i : ℂ)*v i

def finiteComplexRealEmbed (z : RadiusProduct ι X) : ComplexRadiusProduct ι X :=
  (z.1,fun j ↦ (z.2 j : ℂ))

def finiteComplexRealSlice (F : ComplexRadiusProduct ι X → (ι→ℂ)) (i : ι)
    (z : RadiusProduct ι X) : ℂ := F (finiteComplexRealEmbed z) i

theorem finiteComplexRealEmbed_mem (U : Set X) (r : ℝ) (z : RadiusProduct ι X)
    (hz : z∈finiteSignedRadiusBox U r) : finiteComplexRealEmbed z∈finiteComplexDiskBox U r := by
  refine ⟨hz.1,?_⟩
  intro j hj
  change ‖(z.2 j : ℂ)‖<r
  simpa only [Complex.norm_real,Real.norm_eq_abs] using abs_lt.mpr (hz.2 j hj)

variable [DecidableEq ι]

def finiteCircleFlip (j : ι) : ι→Circle := fun k ↦ if k=j then -1 else 1

theorem finiteCircleFlip_coe (j k : ι) : (finiteCircleFlip j k : ℂ)=(axisSign j k : ℂ) := by
  by_cases h : k=j <;> simp [finiteCircleFlip,axisSign,h]

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem finiteComplexRealEmbed_flip (j : ι) (z : RadiusProduct ι X) :
    finiteComplexRealEmbed (radiusBoxFlip X j z)=
      (z.1,finiteCircleRotate (finiteCircleFlip j) (finiteComplexRealEmbed z).2) := by
  apply Prod.ext
  · rfl
  · funext k
    change (((radiusBoxFlip X j z).2 k : ℝ) : ℂ)=(finiteCircleFlip j k:ℂ)*(z.2 k:ℂ)
    rw [radiusBoxFlip_coord,finiteCircleFlip_coe,Complex.ofReal_mul]

variable [Fintype ι]

omit [DecidableEq ι] in
theorem finiteComplexRealEmbed_contDiff :
    ContDiff ℝ ∞ (finiteComplexRealEmbed (ι:=ι) (X:=X)) := by
  have hC : ContDiff ℝ ∞ (fun z : RadiusProduct ι X ↦ fun i : ι ↦ (z.2 i:ℂ)) :=
    contDiff_pi.mpr (fun i ↦ Complex.ofRealCLM.contDiff.comp ((boxAxisEval X i).contDiff))
  exact contDiff_fst.prodMk hC

variable (F : ComplexRadiusProduct ι X → (ι→ℂ)) (U : Set X) (r : ℝ)
  (hF : ContDiffOn ℝ ∞ F (finiteComplexDiskBox (ι:=ι) U r))
  (hEq : ∀p∈finiteComplexDiskBox (ι:=ι) U r,∀t : ι→Circle,
    F (p.1,finiteCircleRotate t p.2)=finiteCircleRotate t (F p))
local notation "W" => finiteSignedRadiusBox (ι:=ι) U r
local notation "D" => finiteHalfSquaredRadiusBox (ι:=ι) U r

omit [DecidableEq ι] in
include hF in
theorem finiteComplexRealSlice_contDiffOn (i : ι) :
    ContDiffOn ℝ ∞ (finiteComplexRealSlice F i) W :=
  (contDiffOn_pi.mp (hF.comp finiteComplexRealEmbed_contDiff.contDiffOn
    (fun z hz ↦ finiteComplexRealEmbed_mem U r z hz))) i

omit [Fintype ι] in
include hEq in
/-- Restrict actual full coordinate-circle equivariance to the true
real slice: odd in precisely the output coordinate, even in all rest. -/
theorem finiteComplexRealSlice_character (i j : ι) (z : RadiusProduct ι X) (hz : z∈W) :
    finiteComplexRealSlice F i (radiusBoxFlip X j z)=axisSign j i • finiteComplexRealSlice F i z := by
  have h := congrFun (hEq (finiteComplexRealEmbed z) (finiteComplexRealEmbed_mem U r z hz)
    (finiteCircleFlip j)) i
  unfold finiteComplexRealSlice
  rw [finiteComplexRealEmbed_flip]
  change F (z.1,finiteCircleRotate (finiteCircleFlip j) (finiteComplexRealEmbed z).2) i =
    (axisSign j i : ℂ)*F (finiteComplexRealEmbed z) i
  have hf : (finiteComplexRealEmbed z).1=z.1 := rfl
  rw [hf] at h
  simpa only [finiteCircleRotate,finiteCircleFlip_coe] using h

/-- The phase candidate is an explicit average, evaluated in the
actual simultaneous squared radii, not chosen independently on faces. -/
def finiteComplexPhaseCoefficient (z : RadiusProduct ι X) (i : ι) : ℂ :=
  finiteBoxSqrtDescend (finiteAxisAverage (finiteComplexRealSlice F i) i) z

variable (hU : IsOpen U) (hr : 0<r)

include hF hEq hU hr in
/-- Genuine simultaneous smoothness of the complex phase coefficients
as functions of all squared radii, including their face intersections. -/
theorem finiteComplexPhaseCoefficient_smooth :
    ContDiffOn ℝ ∞ (finiteComplexPhaseCoefficient F) D := by
  apply contDiffOn_pi.mpr
  intro i
  have hS := finiteComplexRealSlice_contDiffOn F U r hF i
  apply finiteBoxSqrtDescend_contDiffOn U hU r hr
    (finiteAxisAverage (finiteComplexRealSlice F i) i)
    (finiteAxisAverage_contDiffOn (finiteComplexRealSlice F i) U hU r hS i)
  exact finiteAxisAverage_even_of_character (finiteComplexRealSlice F i) U hU r hS i
    (finiteComplexRealSlice_character F U r hEq i)
end CannasHarness.Chapter28FiniteComplexRealSlice
