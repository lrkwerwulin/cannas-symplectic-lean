import CannasHarness.Chapter28ActualClosedConvexIntervalAverage
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Chapter28ActualClosedStripHadamard
open CannasHarness.Chapter28ActualClosedConvexIntervalAverage

variable {P V:Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def signedRadiusBox (C:Set P) (r:ℝ) : Set (P×ℝ) := C×ˢIcc (-r) r

def meridianJet (C:Set P) (r:ℝ) (g:P×ℝ→V) (x:P×ℝ) : V :=
  fderivWithin ℝ g (signedRadiusBox C r) x (0,1)

def scaleMeridian (q:(P×ℝ)×ℝ) : P×ℝ := (q.1.1,q.2*q.1.2)

def actualMeridianDivision (C:Set P) (r:ℝ) (g:P×ℝ→V) (x:P×ℝ) : V :=
  ∫t : ℝ in 0..1,meridianJet C r g (scaleMeridian (x,t))

omit [NormedSpace ℝ P] in
private theorem signedRadiusBox_interior_nonempty (C:Set P) (r:ℝ) (hr:0<r)
    (hC:(interior C).Nonempty) : (interior (signedRadiusBox C r)).Nonempty := by
  obtain ⟨p,hp⟩ := hC
  rw [signedRadiusBox,interior_prod_eq,interior_Icc]
  exact ⟨(p,0),hp,neg_lt_zero.mpr hr,hr⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem scaleMeridian_mapsTo (C:Set P) (r:ℝ) :
    MapsTo (scaleMeridian (P:=P)) (signedRadiusBox C r×ˢIcc 0 1) (signedRadiusBox C r) := by
  rintro ⟨⟨p,s⟩,t⟩ ⟨⟨hp,hs⟩,ht⟩
  refine ⟨hp,abs_le.mp ?_⟩
  calc
    |t*s|=t*|s| := by rw [abs_mul,abs_of_nonneg ht.1]
    _≤1*|s| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg s)
    _≤r := by simpa using abs_le.mpr hs

theorem actualMeridianJet_smooth (C:Set P) (r:ℝ) (hr:0<r)
    (hCv:Convex ℝ C) (hInt:(interior C).Nonempty)
    (g:P×ℝ→V) (hg:ContDiffOn ℝ ∞ g (signedRadiusBox C r)) :
    ContDiffOn ℝ ∞ (meridianJet C r g) (signedRadiusBox C r) := by
  have hD := uniqueDiffOn_convex (hCv.prod (convex_Icc (-r) r))
    (signedRadiusBox_interior_nonempty C r hr hInt)
  exact (ContinuousLinearMap.apply ℝ V ((0:P),(1:ℝ))).contDiff.comp_contDiffOn
    (hg.fderivWithin hD (by simp))

/-- Actual smooth division on a product of a parameter body and
a symmetric real interval. The displayed integral is smooth also
at zero and at the other corners, without a division by radius. -/
theorem actualMeridianDivision_smooth (C:Set P) (r:ℝ) (hr:0<r)
    (hCl:IsClosed C) (hCv:Convex ℝ C) (hInt:(interior C).Nonempty)
    (g:P×ℝ→V) (hg:ContDiffOn ℝ ∞ g (signedRadiusBox C r)) :
    ContDiffOn ℝ ∞ (actualMeridianDivision C r g) (signedRadiusBox C r) := by
  have hScale : ContDiff ℝ ∞ (scaleMeridian (P:=P)) := by
    unfold scaleMeridian
    fun_prop
  exact actualClosedConvexAverage_contDiffOn (signedRadiusBox C r)
    (hCl.prod isClosed_Icc) (hCv.prod (convex_Icc (-r) r))
    (signedRadiusBox_interior_nonempty C r hr hInt) _
    ((actualMeridianJet_smooth C r hr hCv hInt g hg).comp hScale.contDiffOn
      (scaleMeridian_mapsTo C r))

/-- The actual first radial jet has the opposite reflection
parity. The full derivative identity also retains parameter jets. -/
theorem actualMeridianFullJet_reflection (C:Set P) (r:ℝ) (hr:0<r)
    (hCv:Convex ℝ C) (hInt:(interior C).Nonempty) (g:P×ℝ→V)
    (hg:ContDiffOn ℝ ∞ g (signedRadiusBox C r)) (a:ℝ)
    (hParity:∀x∈signedRadiusBox C r,g (x.1,-x.2)=a•g x)
    (x:P×ℝ) (hx:x∈signedRadiusBox C r) (v:P×ℝ) :
    fderivWithin ℝ g (signedRadiusBox C r) (x.1,-x.2) (v.1,-v.2)=
      a•fderivWithin ℝ g (signedRadiusBox C r) x v := by
  let D := signedRadiusBox C r
  let hD := uniqueDiffOn_convex (hCv.prod (convex_Icc (-r) r))
    (signedRadiusBox_interior_nonempty C r hr hInt)
  let L : (P×ℝ)→L[ℝ](P×ℝ) := (ContinuousLinearMap.fst ℝ P ℝ).prod (-ContinuousLinearMap.snd ℝ P ℝ)
  have hL (w:P×ℝ) : L w=(w.1,-w.2) := rfl
  have hM : MapsTo L D D := by
    intro q hq
    rw [hL]
    exact ⟨hq.1,by
      have hrq : -r≤q.2 ∧ q.2≤r := hq.2
      constructor <;> linarith⟩
  have hF (w:P×ℝ) (hw:w∈D) : HasFDerivWithinAt g (fderivWithin ℝ g D w) D w :=
    ((hg w hw).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hComp := (hF (L x) (hM hx)).comp x L.hasFDerivAt.hasFDerivWithinAt hM
  have hK := hComp.congr' (fun w hw↦(hParity w hw).symm) hx
  have ee := hK.fderivWithin (hD x hx)
  have hh := ((hF x hx).const_smul a).fderivWithin (hD x hx)
  have he := ee.symm.trans hh
  exact congrArg (fun T:(P×ℝ)→L[ℝ]V↦T v) he

theorem actualMeridianJet_reflection (C:Set P) (r:ℝ) (hr:0<r)
    (hCv:Convex ℝ C) (hInt:(interior C).Nonempty) (g:P×ℝ→V)
    (hg:ContDiffOn ℝ ∞ g (signedRadiusBox C r)) (a:ℝ)
    (hParity:∀x∈signedRadiusBox C r,g (x.1,-x.2)=a•g x)
    (x:P×ℝ) (hx:x∈signedRadiusBox C r) :
    meridianJet C r g (x.1,-x.2)=(-a)•meridianJet C r g x := by
  have h := actualMeridianFullJet_reflection C r hr hCv hInt g hg a hParity x hx (0,-1)
  have hv : ((0:P),(-1:ℝ))=-((0:P),(1:ℝ)) := by simp
  change fderivWithin ℝ g (signedRadiusBox C r) (x.1,-x.2) (0,-(-1:ℝ))=
    a•fderivWithin ℝ g (signedRadiusBox C r) x (0,-1) at h
  rwa [neg_neg,hv,map_neg,smul_neg,←neg_smul] at h

theorem actualMeridianDivision_even_of_odd (C:Set P) (r:ℝ) (hr:0<r)
    (hCv:Convex ℝ C) (hInt:(interior C).Nonempty) (g:P×ℝ→V)
    (hg:ContDiffOn ℝ ∞ g (signedRadiusBox C r))
    (hOdd:∀x∈signedRadiusBox C r,g (x.1,-x.2)= -g x)
    (x:P×ℝ) (hx:x∈signedRadiusBox C r) :
    actualMeridianDivision C r g (x.1,-x.2)=actualMeridianDivision C r g x := by
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t∈Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  have hs := scaleMeridian_mapsTo C r (show (x,t)∈signedRadiusBox C r×ˢIcc 0 1 from ⟨hx,ht'⟩)
  have hh := actualMeridianJet_reflection C r hr hCv hInt g hg (-1)
    (fun q hq↦by simpa only [neg_smul,one_smul] using hOdd q hq)
    (scaleMeridian (x,t)) hs
  simpa only [scaleMeridian,mul_neg,neg_neg,one_smul] using hh

variable [CompleteSpace V]

/-- Exact fundamental theorem on the real segment, not merely a
pointwise quotient formula away from zero. -/
theorem actualMeridianDivision_factor (C:Set P) (r:ℝ) (hr:0<r)
    (hCv:Convex ℝ C) (hInt:(interior C).Nonempty) (g:P×ℝ→V)
    (hg:ContDiffOn ℝ ∞ g (signedRadiusBox C r)) (x:P×ℝ) (hx:x∈signedRadiusBox C r) :
    g x-g (x.1,0)=x.2•actualMeridianDivision C r g x := by
  let D := signedRadiusBox C r
  let S := Icc (0:ℝ) 1
  let J : ℝ→P×ℝ := fun t↦scaleMeridian (x,t)
  have hJ (t:ℝ) : HasDerivAt J (0,x.2) t :=
    (hasDerivAt_const t x.1).prodMk (hasDerivAt_mul_const x.2)
  have hMaps : MapsTo J S D := fun t ht↦scaleMeridian_mapsTo C r
    (show (x,t)∈signedRadiusBox C r×ˢIcc 0 1 from ⟨hx,ht⟩)
  have hC : ContinuousOn J S := fun t _↦(hJ t).continuousAt.continuousWithinAt
  have hL (t:ℝ) (ht:t∈Ioo (0:ℝ) 1) :
      HasDerivAt (g∘J) (x.2•meridianJet C r g (J t)) t := by
    have ht' : t∈S := Ioo_subset_Icc_self ht
    have hgd := ((hg (J t) (hMaps ht')).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h := (hgd.comp_hasDerivWithinAt t (hJ t).hasDerivWithinAt hMaps).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
    have hj : ((0:P),x.2)=x.2•((0:P),(1:ℝ)) := by simp
    rw [hj,map_smul] at h
    exact h
  have hI : ContinuousOn (fun t↦x.2•meridianJet C r g (J t)) S :=
    continuousOn_const.smul ((actualMeridianJet_smooth C r hr hCv hInt g hg).continuousOn.comp hC hMaps)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hg.continuousOn.comp hC hMaps) hL (hI.intervalIntegrable_of_Icc zero_le_one)
  simpa only [intervalIntegral.integral_smul,Function.comp_apply,J,scaleMeridian,one_mul,zero_mul,Prod.eta,
    actualMeridianDivision] using hh.symm

#print axioms actualMeridianDivision_smooth
#print axioms actualMeridianJet_reflection
#print axioms actualMeridianDivision_even_of_odd
#print axioms actualMeridianDivision_factor
end CannasHarness.Chapter28ActualClosedStripHadamard
