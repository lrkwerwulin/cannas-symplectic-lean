import CannasHarness.Chapter28FiniteRadiusAxisDivision
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff Interval
namespace CannasHarness.Chapter28FiniteRadiusAxisParity
open CannasHarness.Chapter28FiniteSquaredRadiusBox
open CannasHarness.Chapter28FiniteRadiusAxisGeometry
open CannasHarness.Chapter28FiniteRadiusAxisDivision

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Y" => RadiusProduct ι X

omit [Fintype ι] in
theorem radiusBoxFlip_fix_on_axis_zero (i : ι) (z : Y) (hz : z.2 i=0) :
    radiusBoxFlip X i z=z := by
  apply Prod.ext
  · rfl
  · funext j
    rw [radiusBoxFlip_coord]
    by_cases h : j=i
    · subst j
      rw [hz,mul_zero]
    · simp [axisSign,h]

/-- The actual i-th axis derivative of f. -/
def boxAxisDerivative (f : Y→V) (i : ι) (z : Y) : V :=
  fderiv ℝ f z (boxAxisVector X i)

variable (f : RadiusProduct ι X → V) (U : Set X) (hU : IsOpen U) (r : ℝ)
  (hf : ContDiffOn ℝ ∞ f (finiteSignedRadiusBox (ι:=ι) U r))
local notation "W" => finiteSignedRadiusBox (ι:=ι) U r

include hU hf in
theorem boxAxisDerivative_contDiffOn (i : ι) :
    ContDiffOn ℝ ∞ (boxAxisDerivative f i) W :=
  (ContinuousLinearMap.apply ℝ V (boxAxisVector X i)).contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen (finiteSignedRadiusBox_isOpen (ι:=ι) U hU r) (by simp))

include hU hf in
/-- Differentiate actual sign-equivariance on the open simultaneous
signed window, for one reflection and arbitrary scalar multiplier. -/
theorem fderiv_radiusBoxFlip_mul (j : ι) (a : ℝ)
    (hSym : ∀z∈W,f (radiusBoxFlip X j z)=a•f z) (z : Y) (hz : z∈W) :
    (fderiv ℝ f (radiusBoxFlip X j z)).comp (radiusBoxFlip X j)=a•fderiv ℝ f z := by
  have hW := finiteSignedRadiusBox_isOpen (ι:=ι) U hU r
  have hz' := radiusBoxFlip_mem X U r j z hz
  have hd (w : Y) (hw : w∈W) := ((hf.contDiffAt (hW.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
  have hA := ((hd _ hz').comp z (radiusBoxFlip X j).hasFDerivAt).fderiv
  have hB := ((hd z hz).const_smul a).fderiv
  have hE : f∘radiusBoxFlip X j =ᶠ[𝓝 z] (fun w↦a•f w) := by
    filter_upwards [hW.mem_nhds hz] with w hw
    exact hSym w hw
  exact hA.symm.trans (hE.fderiv_eq.trans hB)

variable (hEven : ∀(j : ι) (z : RadiusProduct ι X), z∈finiteSignedRadiusBox U r → f (radiusBoxFlip X j z)=f z)

include hU hf hEven in
/-- The i-th actual transverse derivative becomes odd in the i-th
signed radius and remains even in every other signed radius. -/
theorem boxAxisDerivative_parity_of_even (i j : ι) (z : Y) (hz : z∈W) :
    boxAxisDerivative f i (radiusBoxFlip X j z)=axisSign j i • boxAxisDerivative f i z := by
  let a := axisSign j i
  have hp : a*a=1 := by by_cases h : i=j <;> simp [a,axisSign,h]
  have hE := fderiv_radiusBoxFlip_mul f U hU r hf j (1:ℝ)
    (fun w hw↦by rw [one_smul];exact hEven j w hw) z hz
  have hA := congrArg (fun L : Y→L[ℝ]V↦L (boxAxisVector X i)) hE
  change fderiv ℝ f (radiusBoxFlip X j z) (radiusBoxFlip X j (boxAxisVector X i))=
    (1:ℝ)•fderiv ℝ f z (boxAxisVector X i) at hA
  rw [radiusBoxFlip_vector,map_smul,one_smul] at hA
  have hT : a•boxAxisDerivative f i (radiusBoxFlip X j z)=boxAxisDerivative f i z := hA
  calc
    boxAxisDerivative f i (radiusBoxFlip X j z) =
        a•(a•boxAxisDerivative f i (radiusBoxFlip X j z)) := by rw [smul_smul,hp,one_smul]
    _ = a•boxAxisDerivative f i z := congrArg (a•·) hT

omit [Fintype ι] in
/-- Any genuine output with the sign parity of the selected coordinate
vanishes when that coordinate is zero. -/
theorem parity_axis_eq_zero (i : ι)
    (hP : ∀j z,z∈W → f (radiusBoxFlip X j z)=axisSign j i • f z) (z : Y) (hz : z∈W)
    (h0 : z.2 i=0) : f z=0 := by
  have he := hP i z hz
  rw [radiusBoxFlip_fix_on_axis_zero i z h0] at he
  have he' : f z= -f z := by simpa [axisSign] using he
  have h2 : (2:ℝ)•f z=0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr he'
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)


include hU hf in
/-- A real Hadamard division along one axis removes exactly its odd
character. The same smooth quotient is even in every signed radius,
including intersections of multiple collapsed axes. -/
theorem finiteAxisAverage_even_of_character (i : ι)
    (hP : ∀j z,z∈W → f (radiusBoxFlip X j z)=axisSign j i • f z)
    (j : ι) (z : Y) (hz : z∈W) :
    finiteAxisAverage f i (radiusBoxFlip X j z)=finiteAxisAverage f i z := by
  unfold finiteAxisAverage
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t∈Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  have hM := radiusBoxShrink_mem X U r i z hz t ht'
  let p := radiusBoxShrink X i (z,t)
  change fderiv ℝ f (radiusBoxShrink X i (radiusBoxFlip X j z,t)) (boxAxisVector X i)=
    fderiv ℝ f p (boxAxisVector X i)
  rw [radiusBoxShrink_flip]
  have he := fderiv_radiusBoxFlip_mul f U hU r hf j (axisSign j i) (hP j) p hM
  have h := congrArg (fun L : Y→L[ℝ]V↦L (boxAxisVector X i)) he
  change fderiv ℝ f (radiusBoxFlip X j p) (radiusBoxFlip X j (boxAxisVector X i))=
    axisSign j i • fderiv ℝ f p (boxAxisVector X i) at h
  rw [radiusBoxFlip_vector,map_smul] at h
  have h' := congrArg ((axisSign j i)⁻¹ • ·) h
  simpa only [smul_smul,inv_mul_cancel₀ (axisSign_ne_zero j i),one_smul,p] using h'
end CannasHarness.Chapter28FiniteRadiusAxisParity
