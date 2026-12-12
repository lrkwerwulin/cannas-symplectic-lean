import CannasHarness.Chapter28FiniteRadiusAxisGeometry
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Chapter28FiniteRadiusAxisDivision
open CannasHarness.Chapter28FiniteSquaredRadiusBox
open CannasHarness.Chapter28FiniteRadiusAxisGeometry
open CannasHarness.Ch27MorseTaylor

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
local notation "Y" => RadiusProduct ι X

/-- Actual native Hadamard quotient in the chosen coordinate with all
other signed radii retained as joint parameters. -/
def finiteAxisAverage (f : Y→V) (i : ι) (z : Y) : V :=
  ∫ t : ℝ in 0..1, fderiv ℝ f (radiusBoxShrink X i (z,t)) (boxAxisVector X i)

variable (f : RadiusProduct ι X → V) (U : Set X) (hU : IsOpen U) (r : ℝ)
  (hf : ContDiffOn ℝ ∞ f (finiteSignedRadiusBox (ι:=ι) U r))
local notation "W" => finiteSignedRadiusBox (ι:=ι) U r

include f hU hf in
theorem finiteAxisAverage_contDiffOn (i : ι) : ContDiffOn ℝ ∞ (fun z : Y ↦ finiteAxisAverage (ι:=ι) (X:=X) (V:=V) f i z) W := by
  have hW := finiteSignedRadiusBox_isOpen (ι:=ι) U hU r
  let C := radiusBoxShrink X i
  let O := C ⁻¹' W
  have hc := radiusBoxShrink_contDiff X i
  have hO : IsOpen O := hW.preimage hc.continuous
  let G : Y × ℝ → V := fun w ↦ fderiv ℝ f (C w) (boxAxisVector X i)
  have hG : ContDiffOn ℝ ∞ G O :=
    (ContinuousLinearMap.apply ℝ V (boxAxisVector X i)).contDiff.comp_contDiffOn
      ((hf.fderiv_of_isOpen hW (by simp)).comp hc.contDiffOn (fun _ h↦h))
  exact actual_interval_average_contDiffOn G O hO hG W hW
    (fun z hz t ht↦radiusBoxShrink_mem X U r i z hz t ht)

include f hU hf in
/-- Exact signed factorization including the collapsed wall. The FTC
uses the actual coordinate-line derivative, not a supplied quotient. -/
theorem finiteAxisAverage_factor (i : ι) (hf0 : ∀z∈W,z.2 i=0→f z=0) (z : Y) (hz : z∈W) :
    f z=z.2 i • finiteAxisAverage f i z := by
  have hW := finiteSignedRadiusBox_isOpen (ι:=ι) U hU r
  let C : ℝ→Y := fun t↦radiusBoxShrink X i (z,t)
  let G : ℝ → V := fun t ↦ fderiv ℝ f (C t) (boxAxisVector X i)
  have hs : MapsTo C (Icc (0:ℝ) 1) W := fun t ht↦radiusBoxShrink_mem X U r i z hz t ht
  have hc : ContDiff ℝ ∞ C := (radiusBoxShrink_contDiff X i).comp (contDiff_const.prodMk contDiff_id)
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ f) W := hf.fderiv_of_isOpen hW (by simp)
  have hG : ContinuousOn G (Icc (0:ℝ) 1) :=
    (ContinuousLinearMap.apply ℝ V (boxAxisVector X i)).continuous.comp_continuousOn
      (hD.continuousOn.comp hc.continuous.continuousOn hs)
  have hd (t : ℝ) (ht : t∈uIcc (0:ℝ) 1) : HasDerivAt (f∘C) (z.2 i • G t) t := by
    have ht' : t∈Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    have hf' := ((hf.contDiffAt (hW.mem_nhds (hs ht'))).differentiableAt (by simp)).hasFDerivAt
    have hC := radiusBoxShrink_line_derivative X i z t
    have h := hf'.comp_hasDerivAt t hC
    rw [map_smul] at h
    exact h
  have hi : IntervalIntegrable (fun t↦z.2 i • G t) volume 0 1 :=
    (continuousOn_const.smul hG).intervalIntegrable_of_Icc zero_le_one
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have h0 : (f∘C) 0=0 := hf0 (C 0) (hs ⟨le_rfl,zero_le_one⟩)
    (radiusBoxShrink_zero_axis X i z)
  have h1 : (f∘C) 1=f z := congrArg f (radiusBoxShrink_one X i z)
  rw [intervalIntegral.integral_smul,h0,h1,sub_zero] at he
  exact he.symm
end CannasHarness.Chapter28FiniteRadiusAxisDivision
