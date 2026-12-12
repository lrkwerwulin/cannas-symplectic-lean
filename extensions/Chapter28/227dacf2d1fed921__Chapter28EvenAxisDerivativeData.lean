import CannasHarness.Chapter28SmoothAxisDivision
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Chapter28EvenAxisDerivativeData
open CannasHarness.Chapter28SmoothAxisDivision

variable (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
/-- Actual reflection of the signed real radius, as a native CLM. -/
def axisReflect : (X × ℝ)→L[ℝ](X × ℝ) :=
  (ContinuousLinearMap.fst ℝ X ℝ).prod (-(ContinuousLinearMap.snd ℝ X ℝ))

def axisHorizontalProjection : (X × ℝ)→L[ℝ](X × ℝ) :=
  (ContinuousLinearMap.fst ℝ X ℝ).prod 0

theorem axisReflect_apply (z : X × ℝ) : axisReflect X z=(z.1,-z.2) := rfl
theorem axisHorizontalProjection_apply (z : X × ℝ) : axisHorizontalProjection X z=(z.1,0) := rfl

variable {X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (f : X × ℝ→V) (U : Set X) (hU : IsOpen U) (r : ℝ)
  (hf : ContDiffOn ℝ ∞ f (U×ˢIoo (-r) r))
  (hEven : ∀z∈U×ˢIoo (-r) r,f (axisReflect X z)=f z)
local notation "W" => U×ˢIoo (-r) r
local notation "sigma" => axisReflect X

theorem axisReflect_mem (z : X × ℝ) (hz : z∈W) : sigma z∈W :=
  ⟨hz.1,abs_lt.mp (by simpa only [axisReflect_apply,abs_neg] using abs_lt.mpr hz.2)⟩

include hU hf hEven in
/-- Literal original Fréchet derivative of an even-axis map under the
actual reflection, from differentiating equality on the open domain. -/
theorem evenAxis_fderiv_reflect (z : X × ℝ) (hz : z∈W) :
    (fderiv ℝ f (sigma z)).comp sigma=fderiv ℝ f z := by
  have hW : IsOpen W := hU.prod isOpen_Ioo
  have hz' := axisReflect_mem U r z hz
  have hd := ((hf.contDiffAt (hW.mem_nhds hz')).differentiableAt (by simp)).hasFDerivAt
  have hD := (hd.comp z (sigma).hasFDerivAt).fderiv
  have he : f∘sigma=ᶠ[𝓝 z] f := by
    filter_upwards [hW.mem_nhds hz] with w hw
    exact hEven w hw
  exact hD.symm.trans he.fderiv_eq

/-- Transverse partial derivative in the genuine signed-axis direction. -/
def axisTransverseDerivative (z : X × ℝ) : V := fderiv ℝ f z (0,1)
local notation "T" => axisTransverseDerivative f

include hU hf in
theorem axisTransverseDerivative_contDiffOn : ContDiffOn ℝ ∞ T W :=
  (ContinuousLinearMap.apply ℝ V ((0,1):X×ℝ)).contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen (hU.prod isOpen_Ioo) (by simp))

include hU hf hEven in
theorem evenAxis_transverse_odd (x : X) (hx : x∈U) (s : ℝ) (hs : s∈Ioo (-r) r) :
    T (x,-s)= -T (x,s) := by
  have h := congrArg (fun L : (X×ℝ)→L[ℝ]V↦L (-(0,1))) (evenAxis_fderiv_reflect f U hU r hf hEven (x,s) ⟨hx,hs⟩)
  change (fderiv ℝ f (x,-s)) ((sigma) (-(0,1)))=(fderiv ℝ f (x,s)) (-(0,1)) at h
  have he : (sigma) (-(0,1))=((0,1):X×ℝ) := by rw [axisReflect_apply];simp
  rw [he,map_neg] at h
  exact h

include hU hf hEven in
theorem evenAxis_transverse_zero (hr : 0<r) (x : X) (hx : x∈U) : T (x,0)=0 := by
  have he : T (x,0)= -T (x,0) := by
    simpa only [neg_zero] using evenAxis_transverse_odd f U hU r hf hEven x hx 0 ⟨neg_lt_zero.mpr hr,hr⟩
  have hh : (2:ℝ)•T (x,0)=0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr he
  exact (smul_eq_zero.mp hh).resolve_left (by norm_num)

variable [CompleteSpace V]

/-- Actual candidate derivative for the squared-radius descent. The
signed-radius coefficient is defined with the verified smooth division,
not by a future smoothness assumption in the squared variable. -/
def squaredAxisDerivativeModel (z : X × ℝ) : (X×ℝ)→L[ℝ]V :=
  (fderiv ℝ f z).comp (axisHorizontalProjection X)+
    (ContinuousLinearMap.snd ℝ X ℝ).smulRight ((1/2:ℝ)•axisDerivativeAverage T z)
local notation "DD" => squaredAxisDerivativeModel f

omit [CompleteSpace V] in
theorem squaredAxisDerivativeModel_apply (z v : X × ℝ) :
    DD z v=fderiv ℝ f z (v.1,0)+v.2•((1/2:ℝ)•axisDerivativeAverage T z) := rfl

include hU hf in
theorem squaredAxisDerivativeModel_contDiffOn : ContDiffOn ℝ ∞ DD W := by
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f) W := hf.fderiv_of_isOpen (hU.prod isOpen_Ioo) (by simp)
  have hQ := axisDerivativeAverage_contDiffOn T U hU r (axisTransverseDerivative_contDiffOn f U hU r hf)
  exact (hD.clm_comp contDiffOn_const).add
    ((ContinuousLinearMap.smulRightL ℝ (X×ℝ) V (ContinuousLinearMap.snd ℝ X ℝ)).contDiff.comp_contDiffOn
      (contDiffOn_const.smul hQ))

include hU hf hEven in
theorem squaredAxisDerivativeModel_even (hr : 0<r) (z : X × ℝ) (hz : z∈W) :
    DD (sigma z)=DD z := by
  have h0 := fun x hx↦evenAxis_transverse_zero f U hU r hf hEven hr x hx
  have ho := fun x hx s hs↦evenAxis_transverse_odd f U hU r hf hEven x hx s hs
  have hQ : axisDerivativeAverage T (sigma z)=axisDerivativeAverage T z :=
    axisDerivativeAverage_even_of_odd T U hU r (axisTransverseDerivative_contDiffOn f U hU r hf)
      h0 ho z.1 hz.1 z.2 hz.2
  apply ContinuousLinearMap.ext
  intro v
  rw [squaredAxisDerivativeModel_apply,squaredAxisDerivativeModel_apply,hQ]
  have h := congrArg (fun L : (X×ℝ)→L[ℝ]V↦L (v.1,0)) (evenAxis_fderiv_reflect f U hU r hf hEven z hz)
  change fderiv ℝ f (sigma z) (v.1,-(0:ℝ))=fderiv ℝ f z (v.1,0) at h
  rw [neg_zero] at h
  rw [h]
end CannasHarness.Chapter28EvenAxisDerivativeData
