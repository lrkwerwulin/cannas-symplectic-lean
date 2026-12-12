import CannasHarness.Chapter28ActualEvenSquaredRadius
import Mathlib.Analysis.Complex.Circle

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Chapter28ActualCircleSingularRadialFactor
open CannasHarness.Chapter28ActualClosedStripHadamard
open CannasHarness.Chapter28ActualEvenSquaredRadius

variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def complexRadiusBox (C:Set P) (r:ℝ) : Set (P × Complex) := C×ˢclosedBall 0 r

def actualCircleSignedSlice (f:P × Complex→Complex) (x:P×ℝ) : Complex := f (x.1,(x.2:Complex))

def actualCircleRadialFactor (C:Set P) (r:ℝ) (f:P × Complex→Complex) : P×ℝ→Complex :=
  actualEvenSquareRead (actualMeridianDivision C r (actualCircleSignedSlice f))

/-- The equality is for the literal unit-circle multiplication,
not an infinitesimal surrogate for the stabilizer. -/
def ActualCircleRotationEquivariantOn (f:P × Complex→Complex) (U:Set (P × Complex)) : Prop :=
  ∀ (a:Circle) (x:P × Complex),x∈U→f (x.1,(a:Complex)*x.2)=(a:Complex)*f x

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem actualCircleSignedSlice_odd (C:Set P) (r:ℝ) (f:P × Complex→Complex)
    (hEq:ActualCircleRotationEquivariantOn f (complexRadiusBox C r)) :
    ∀x∈signedRadiusBox C r,actualCircleSignedSlice f (x.1,-x.2)= -actualCircleSignedSlice f x := by
  intro x hx
  have hs : (x.1,(x.2:Complex))∈complexRadiusBox C r := by
    refine ⟨hx.1,?_⟩
    rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr hx.2
  have h := hEq (-1) (x.1,(x.2:Complex)) hs
  change f (x.1,((-x.2:ℝ):Complex))= -f (x.1,(x.2:Complex))
  simpa only [Circle.coe_neg,Circle.coe_one,neg_one_mul,Complex.ofReal_neg] using h

theorem actualCircleSignedSlice_smooth (C:Set P) (r:ℝ) (f:P × Complex→Complex)
    (hF:ContDiffOn ℝ ∞ f (complexRadiusBox C r)) :
    ContDiffOn ℝ ∞ (actualCircleSignedSlice f) (signedRadiusBox C r) := by
  let j : (P×ℝ)→L[ℝ](P × Complex) := (ContinuousLinearMap.id ℝ P).prodMap Complex.ofRealCLM
  apply hF.comp j.contDiff.contDiffOn
  intro x hx
  refine ⟨hx.1,?_⟩
  change (x.2:Complex)∈closedBall (0:Complex) r
  rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr hx.2

/-- Actual complex factorization at an orbit where the rotating
coordinate collapses. The factor is jointly smooth in ordinary
parameters and the squared radius, including at zero. -/
theorem actualCircleRadialFactor_smooth (C:Set P) (r:ℝ) (hr:0<r)
    (hCl:IsClosed C) (hCv:Convex ℝ C) (hInt:(interior C).Nonempty)
    (f:P × Complex→Complex) (hf:ContDiffOn ℝ ∞ f (complexRadiusBox C r))
    (hEq:ActualCircleRotationEquivariantOn f (complexRadiusBox C r)) :
    ContDiffOn ℝ ∞ (actualCircleRadialFactor C r f) (squaredRadiusBox C r) := by
  let g := actualCircleSignedSlice f
  have hg := actualCircleSignedSlice_smooth C r f hf
  exact actualEvenSquareRead_smooth C r hr hCl hCv hInt _ 
    (actualMeridianDivision_smooth C r hr hCl hCv hInt g hg)
    (actualMeridianDivision_even_of_odd C r hr hCv hInt g hg (actualCircleSignedSlice_odd C r f hEq))

theorem actualCircleRadialFactor_center (C:Set P) (r:ℝ) (f:P × Complex→Complex) (p:P) :
    actualCircleRadialFactor C r f (p,0)=meridianJet C r (actualCircleSignedSlice f) (p,0) := by
  simp [actualCircleRadialFactor,actualEvenSquareRead,actualSquareRootRead,actualMeridianDivision,
    scaleMeridian,intervalIntegral.integral_const]

theorem actualCircleRadialFactor_factor (C:Set P) (r:ℝ) (hr:0<r)
    (hCv:Convex ℝ C) (hInt:(interior C).Nonempty) (f:P × Complex→Complex)
    (hf:ContDiffOn ℝ ∞ f (complexRadiusBox C r))
    (hEq:ActualCircleRotationEquivariantOn f (complexRadiusBox C r))
    (x:P × Complex) (hx:x∈complexRadiusBox C r) :
    f x=x.2*actualCircleRadialFactor C r f (x.1,‖x.2‖^2) := by
  let b := ‖x.2‖
  let g := actualCircleSignedSlice f
  let w := actualMeridianDivision C r g (x.1,b)
  have hb : b≤r := mem_closedBall_zero_iff.mp hx.2
  have h0 : g (x.1,0)=0 := by
    have h := actualCircleSignedSlice_odd C r f hEq (x.1,0)
      ⟨hx.1,neg_nonpos.mpr hr.le,hr.le⟩
    rw [neg_zero] at h
    exact neg_eq_self.mp h.symm
  have hw : actualCircleRadialFactor C r f (x.1,‖x.2‖^2)=w := by
    change actualMeridianDivision C r g (x.1,Real.sqrt (‖x.2‖^2))=w
    rw [Real.sqrt_sq (norm_nonneg _)]
  rw [hw]
  by_cases hz:x.2=0
  · change f (x.1,x.2)=x.2*w
    rw [hz,zero_mul]
    simpa only [g,actualCircleSignedSlice,Complex.ofReal_zero] using h0
  have hbc : (b:Complex)≠0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz).ne'
  let a : Circle := ⟨x.2/(b:Complex),mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x.2)]
    exact div_self (norm_pos_iff.mpr hz).ne')⟩
  have he : (a:Complex)*(b:Complex)=x.2 := div_mul_cancel₀ _ hbc
  have hg := actualCircleSignedSlice_smooth C r f hf
  have hDiv := actualMeridianDivision_factor C r hr hCv hInt g hg (x.1,b)
    ⟨hx.1,(neg_nonpos.mpr hr.le).trans (norm_nonneg _),hb⟩
  rw [h0,sub_zero] at hDiv
  have hAction := hEq a (x.1,(b:Complex)) (by
    refine ⟨hx.1,?_⟩
    rw [mem_closedBall_zero_iff,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x.2)]
    exact hb)
  rw [he] at hAction
  change f x=(a:Complex)*g (x.1,b) at hAction
  rw [hAction,hDiv,Complex.real_smul,←mul_assoc,he]

/-- Preserving the original radius makes the factor a genuine
circle-valued phase, including over the collapsed coordinate. -/
theorem actualCircleRadialFactor_unit (C:Set P) (r:ℝ) (hr:0<r)
    (hCl:IsClosed C) (hCv:Convex ℝ C) (hInt:(interior C).Nonempty)
    (f:P × Complex→Complex) (hf:ContDiffOn ℝ ∞ f (complexRadiusBox C r))
    (hEq:ActualCircleRotationEquivariantOn f (complexRadiusBox C r))
    (hNorm:∀x∈complexRadiusBox C r,‖f x‖=‖x.2‖) :
    ∀x∈squaredRadiusBox C r,‖actualCircleRadialFactor C r f x‖=1 := by
  let a := actualCircleRadialFactor C r f
  let Q := squaredRadiusBox C r
  let S := C×ˢIoc (0:ℝ) (r^2)
  have hSQ : S⊆Q := fun _ hx↦⟨hx.1,hx.2.1.le,hx.2.2⟩
  have hQS : Q⊆closure S := by
    rw [closure_prod_eq,closure_Ioc (pow_pos hr 2).ne]
    exact fun _ hx↦⟨subset_closure hx.1,hx.2⟩
  have hE : EqOn (fun x↦‖a x‖) (fun _↦(1:ℝ)) S := by
    rintro ⟨p,s⟩ ⟨hp,hs⟩
    let z : Complex := (Real.sqrt s:Complex)
    have hz : ‖z‖=Real.sqrt s := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg s)]
    have hz2 : ‖z‖^2=s := by rw [hz,Real.sq_sqrt hs.1.le]
    have hM : (p,z)∈complexRadiusBox C r := by
      refine ⟨hp,?_⟩
      rw [mem_closedBall_zero_iff,hz]
      exact (Real.sqrt_le_left hr.le).mpr hs.2
    have h := actualCircleRadialFactor_factor C r hr hCv hInt f hf hEq (p,z) hM
    change f (p,z)=z*a (p,‖z‖^2) at h
    rw [hz2] at h
    have hQ' := hNorm (p,z) hM
    rw [h,norm_mul] at hQ'
    have hn : ‖z‖≠0 := by rw [hz]; exact (Real.sqrt_pos.2 hs.1).ne'
    exact mul_left_cancel₀ hn (hQ'.trans (mul_one _).symm)
  exact hE.of_subset_closure
    ((actualCircleRadialFactor_smooth C r hr hCl hCv hInt f hf hEq).continuousOn.norm)
    continuousOn_const hSQ hQS

#print axioms actualCircleRadialFactor_smooth
#print axioms actualCircleRadialFactor_center
#print axioms actualCircleRadialFactor_factor
#print axioms actualCircleRadialFactor_unit
end CannasHarness.Chapter28ActualCircleSingularRadialFactor
