import CannasHarness.Chapter28ActualNamedJointSquaredRadius
import CannasHarness.Chapter28ActualStockGaugeAttainedMoment

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNamedJointSquaredRadius

variable {I J:Type} [DecidableEq I]

abbrev ActualCollapsedIndex (S:Finset I) := {i:I // i∈S}
abbrev ActualUncollapsedIndex (S:Finset I) := {i:I // i∉S}
abbrev ActualMixedMomentParameters (J:Type) (S:Finset I) := (J→ℝ)×(ActualUncollapsedIndex S→ℝ)
abbrev ActualMixedMomentCoordinates (J:Type) (S:Finset I) :=
  ActualMixedMomentParameters J S×(ActualCollapsedIndex S→ℝ)

local notation "Y" => ActualMixedMomentCoordinates J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)

/-- The chosen zero slots are filled by signed real inputs. The
remaining true slots use the positive square-root of their squared
radius parameters. The original complex labels are untouched. -/
def actualStockMixedLift (S:Finset I) (x:Y S) : W :=
  fun i↦if hi:i∈S then (x.2 ⟨i,hi⟩:Complex) else (Real.sqrt (x.1.2 ⟨i,hi⟩):Complex)

def actualStockMixedDeficit (S:Finset I) (x:Y S) (i:I) : ℝ :=
  if hi:i∈S then x.2 ⟨i,hi⟩ else x.1.2 ⟨i,hi⟩

def actualStockMixedPositiveParameters (S:Finset I) : Set (Y S) :=
  {x | ∀i:ActualUncollapsedIndex S,0<x.1.2 i}

theorem actualStockMixedLift_continuous (S:Finset I) :
    Continuous (actualStockMixedLift (J:=J) S) := by
  apply continuous_pi
  intro i
  by_cases hi:i∈S
  · have h : Continuous (fun x:Y S↦x.2 ⟨i,hi⟩) := (continuous_apply (⟨i,hi⟩:ActualCollapsedIndex S)).comp continuous_snd
    simpa only [actualStockMixedLift,dif_pos hi,Function.comp_def,Complex.ofRealCLM_apply] using Complex.ofRealCLM.continuous.comp h
  · have h : Continuous (fun x:Y S↦x.1.2 ⟨i,hi⟩) :=
      (continuous_apply (⟨i,hi⟩:ActualUncollapsedIndex S)).comp (continuous_snd.comp continuous_fst)
    simpa only [actualStockMixedLift,dif_neg hi,Function.comp_def,Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.continuous.comp (Real.continuous_sqrt.comp h)

variable [Fintype I]

omit [DecidableEq I] in
theorem actualStockMixedPositiveParameters_open (S:Finset I) :
    IsOpen (actualStockMixedPositiveParameters (J:=J) S) := by
  rw [show actualStockMixedPositiveParameters (J:=J) S=(⋂i:ActualUncollapsedIndex S,{x:Y S | 0<x.1.2 i}) from by
    ext x
    simp only [actualStockMixedPositiveParameters,mem_iInter,mem_setOf_eq]]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt continuous_const ((continuous_apply i).comp (continuous_snd.comp continuous_fst))

variable [Fintype J]

theorem actualStockMixedLift_smoothOn (S:Finset I) :
    ContDiffOn ℝ ∞ (actualStockMixedLift (J:=J) S) (actualStockMixedPositiveParameters S) := by
  apply contDiffOn_pi.mpr
  intro i
  by_cases hi:i∈S
  · have hp : ContDiff ℝ ∞ (fun x:Y S↦x.2 ⟨i,hi⟩) :=
      (contDiff_apply ℝ ℝ (⟨i,hi⟩:ActualCollapsedIndex S)).comp contDiff_snd
    simpa only [actualStockMixedLift,dif_pos hi,Function.comp_def,Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.contDiff.comp hp).contDiffOn
  · intro x hx
    have hp : ContDiff ℝ ∞ (fun y:Y S↦y.1.2 ⟨i,hi⟩) :=
      (contDiff_apply ℝ ℝ (⟨i,hi⟩:ActualUncollapsedIndex S)).comp (contDiff_snd.comp contDiff_fst)
    have hR : ContDiffWithinAt ℝ ∞ (fun y:Y S↦Real.sqrt (y.1.2 ⟨i,hi⟩))
        (actualStockMixedPositiveParameters S) x :=
      (Real.contDiffAt_sqrt (hx ⟨i,hi⟩).ne').comp_contDiffWithinAt x hp.contDiffAt.contDiffWithinAt
    have hC := Complex.ofRealCLM.contDiff.contDiffAt.comp_contDiffWithinAt x hR
    simpa only [actualStockMixedLift,dif_neg hi,Function.comp_def,Complex.ofRealCLM_apply] using hC

omit [Fintype I] [Fintype J] in
theorem actualStockMixedLift_normSq_flip (S:Finset I) (j:ActualCollapsedIndex S) (x:Y S) (i:I) :
    ‖actualStockMixedLift S (actualJointFlip j x) i‖^2=‖actualStockMixedLift S x i‖^2 := by
  by_cases hi:i∈S
  · rw [actualStockMixedLift,actualStockMixedLift,dif_pos hi,dif_pos hi]
    change ‖(Function.update x.2 j (-(x.2 j)) ⟨i,hi⟩:Complex)‖^2=‖(x.2 ⟨i,hi⟩:Complex)‖^2
    by_cases he:(⟨i,hi⟩:ActualCollapsedIndex S)=j
    · rw [he,Function.update_self,Complex.ofReal_neg,norm_neg]
    · rw [Function.update_of_ne he]
  · simp only [actualStockMixedLift,dif_neg hi,actualJointFlip]

omit [Fintype I] [Fintype J] in
theorem actualStockMixedLift_normSq_root (S:Finset I) (x:Y S)
    (hP:x∈actualStockMixedPositiveParameters S) (hZ:∀j:ActualCollapsedIndex S,0≤x.2 j) (i:I) :
    ‖actualStockMixedLift S (actualJointRootRead x) i‖^2=actualStockMixedDeficit S x i := by
  by_cases hi:i∈S
  · rw [actualStockMixedLift,actualStockMixedDeficit,dif_pos hi,dif_pos hi]
    change ‖(Real.sqrt (x.2 ⟨i,hi⟩):Complex)‖^2=x.2 ⟨i,hi⟩
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hZ ⟨i,hi⟩)]
  · rw [actualStockMixedLift,actualStockMixedDeficit,dif_neg hi,dif_neg hi]
    change ‖(Real.sqrt (x.1.2 ⟨i,hi⟩):Complex)‖^2=x.1.2 ⟨i,hi⟩
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hP ⟨i,hi⟩).le]

local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "Dₓ" => (D×(F×W))
local notation "X" => (L×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "Iᴸ" => 𝓘(ℝ,D)
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)

/-- Actual inverse free-moment calibration applied to the mixed
native signed meridian. Its angle is the stock identity, and its
uncollapsed slots are read analytically in the positive region. -/
def actualStockMixedMeridian (S:Finset I) (s:Diffeomorph Iₓ Iₓ X X ∞) (x:Y S) : X :=
  s.symm (1,x.1.1,actualStockMixedLift S x)

theorem actualStockMixedMeridian_continuous (S:Finset I) (s:Diffeomorph Iₓ Iₓ X X ∞) :
    Continuous (actualStockMixedMeridian S s) :=
  s.symm.contMDiff_toFun.continuous.comp
    (continuous_const.prodMk ((continuous_fst.comp continuous_fst).prodMk
      (actualStockMixedLift_continuous S)))

theorem actualStockMixedMeridian_smoothOn (S:Finset I) (s:Diffeomorph Iₓ Iₓ X X ∞) :
    ContMDiffOn 𝓘(ℝ,Y S) Iₓ ∞ (actualStockMixedMeridian S s) (actualStockMixedPositiveParameters S) := by
  let U := actualStockMixedPositiveParameters (J:=J) S
  have h : ContDiffOn ℝ ∞ (fun x:Y S↦(x.1.1,actualStockMixedLift S x)) U :=
    (contDiff_fst.fst : ContDiff ℝ ∞ (fun x:Y S↦x.1.1)).contDiffOn.prodMk
      (actualStockMixedLift_smoothOn S)
  have h1 : ContMDiffOn 𝓘(ℝ,Y S) Iᴸ ∞ (fun _ : Y S↦(1:L)) U := contMDiffOn_const
  have h2 : ContMDiffOn 𝓘(ℝ,Y S) Iₓ ∞ (fun x:Y S↦((1:L),x.1.1,actualStockMixedLift S x)) U := by
    simpa only [←modelWithCornersSelf_prod] using h1.prodMk h.contMDiffOn
  exact s.symm.contMDiff_toFun.comp_contMDiffOn h2

#print axioms actualStockMixedPositiveParameters_open
#print axioms actualStockMixedLift_smoothOn
#print axioms actualStockMixedLift_normSq_flip
#print axioms actualStockMixedLift_normSq_root
#print axioms actualStockMixedMeridian_smoothOn
end CannasHarness.Chapter28ActualMixedStockMeridian
