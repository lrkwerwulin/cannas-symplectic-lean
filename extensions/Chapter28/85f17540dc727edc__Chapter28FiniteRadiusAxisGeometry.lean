import CannasHarness.Chapter28FiniteSquaredRadiusBox
import CannasHarness.Chapter27ActualSmoothIntervalAverage
import Mathlib.Analysis.Calculus.Deriv.Prod
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Chapter28FiniteRadiusAxisGeometry
open CannasHarness.Chapter28FiniteSquaredRadiusBox

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
local notation "Y" => RadiusProduct ι X

def boxAxisEval (i : ι) : Y →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι ↦ ℝ) i).comp
    (ContinuousLinearMap.snd ℝ X (ι→ℝ))

def boxAxisVector (i : ι) : Y := (0,Pi.single i 1)

omit [Fintype ι] [DecidableEq ι] in
theorem boxAxisEval_apply (i : ι) (z : Y) : boxAxisEval X i z=z.2 i := rfl

omit [Fintype ι] in
def axisSign (i j : ι) : ℝ := if j=i then -1 else 1

omit [Fintype ι] in
theorem axisSign_ne_zero (i j : ι) : axisSign i j≠0 := by
  by_cases h : j=i <;> simp [axisSign,h]

omit [Fintype ι] in
theorem axisSign_abs (i j : ι) : |axisSign i j|=1 := by
  by_cases h : j=i <;> simp [axisSign,h]

/-- Native reflection of one particular signed radius. -/
def radiusBoxFlip (i : ι) : Y →L[ℝ] Y :=
  (ContinuousLinearMap.fst ℝ X (ι→ℝ)).prod
    (ContinuousLinearMap.pi (fun j ↦ axisSign i j • boxAxisEval X j))

omit [Fintype ι] in
theorem radiusBoxFlip_fst (i : ι) (z : Y) : (radiusBoxFlip X i z).1=z.1 := rfl
omit [Fintype ι] in
theorem radiusBoxFlip_coord (i j : ι) (z : Y) :
    (radiusBoxFlip X i z).2 j=axisSign i j*z.2 j := rfl

omit [Fintype ι] in
theorem radiusBoxFlip_mem (U : Set X) (r : ℝ) (i : ι) (z : Y)
    (hz : z∈finiteSignedRadiusBox U r) : radiusBoxFlip X i z∈finiteSignedRadiusBox U r := by
  refine ⟨hz.1,?_⟩
  intro j hj
  apply abs_lt.mp
  rw [radiusBoxFlip_coord,abs_mul,axisSign_abs,one_mul]
  exact abs_lt.mpr (hz.2 j hj)

omit [Fintype ι] in
theorem radiusBoxFlip_vector (i j : ι) :
    radiusBoxFlip X i (boxAxisVector X j)=axisSign i j • boxAxisVector X j := by
  apply Prod.ext
  · change (0:X)=axisSign i j • (0:X)
    simp
  · funext k
    rw [radiusBoxFlip_coord]
    by_cases h : k=j
    · subst k
      rfl
    · change axisSign i k * ((Pi.single j (1:ℝ) : ι→ℝ) k)=axisSign i j * ((Pi.single j (1:ℝ) : ι→ℝ) k)
      rw [Pi.single_eq_of_ne h,mul_zero,mul_zero]

omit [Fintype ι] in
theorem radiusBoxFlip_horizontal (i : ι) (x : X) :
    radiusBoxFlip X i (x,(0:ι→ℝ))=(x,0) := by
  apply Prod.ext
  · rfl
  · funext j
    rw [radiusBoxFlip_coord]
    exact mul_zero _

/-- Actual joint signed-axis contraction, leaving every other
coordinate and the real parameter unchanged. -/
def radiusBoxShrink (i : ι) (w : Y×ℝ) : Y :=
  (w.1.1,fun j ↦ if j=i then w.2*w.1.2 j else w.1.2 j)

omit [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem radiusBoxShrink_coord (i j : ι) (z : Y) (t : ℝ) :
    (radiusBoxShrink X i (z,t)).2 j=if j=i then t*z.2 j else z.2 j := rfl

theorem radiusBoxShrink_contDiff (i : ι) :
    ContDiff ℝ ∞ (radiusBoxShrink X i) := by
  have hX : ContDiff ℝ ∞ (fun w : Y×ℝ ↦ w.1.1) := contDiff_fst.comp contDiff_fst
  have h (j : ι) : ContDiff ℝ ∞ (fun w : Y×ℝ ↦ w.1.2 j) :=
    (boxAxisEval X j).contDiff.comp contDiff_fst
  have hP : ContDiff ℝ ∞ (fun w : Y×ℝ ↦ fun j : ι ↦ if j=i then w.2*w.1.2 j else w.1.2 j) := by
    apply contDiff_pi.mpr
    intro j
    by_cases hj : j=i
    · simpa only [if_pos hj] using contDiff_snd.mul (h j)
    · simpa only [if_neg hj] using h j
  exact hX.prodMk hP

omit [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem radiusBoxShrink_mem (U : Set X) (r : ℝ) (i : ι) (z : Y)
    (hz : z∈finiteSignedRadiusBox U r) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    radiusBoxShrink X i (z,t)∈finiteSignedRadiusBox U r := by
  refine ⟨hz.1,?_⟩
  intro j hj
  rw [radiusBoxShrink_coord]
  by_cases h : j=i
  · rw [if_pos h]
    apply abs_lt.mp
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)).trans_lt
      (by simpa only [one_mul] using abs_lt.mpr (hz.2 j hj))
  · rw [if_neg h]
    exact hz.2 j hj

omit [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem radiusBoxShrink_one (i : ι) (z : Y) : radiusBoxShrink X i (z,1)=z := by
  apply Prod.ext
  · rfl
  · funext j
    rw [radiusBoxShrink_coord,one_mul,ite_self]

omit [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem radiusBoxShrink_zero_axis (i : ι) (z : Y) :
    (radiusBoxShrink X i (z,0)).2 i=0 := by
  rw [radiusBoxShrink_coord,if_pos rfl,zero_mul]

omit [Fintype ι] in
theorem radiusBoxShrink_flip (i j : ι) (z : Y) (t : ℝ) :
    radiusBoxShrink X i (radiusBoxFlip X j z,t)=radiusBoxFlip X j (radiusBoxShrink X i (z,t)) := by
  apply Prod.ext
  · rfl
  · funext k
    rw [radiusBoxShrink_coord,radiusBoxFlip_coord,radiusBoxFlip_coord,radiusBoxShrink_coord]
    by_cases h : k=i
    · rw [if_pos h,if_pos h]
      ring
    · rw [if_neg h,if_neg h]

/-- Actual derivative of the path in a signed box used by FTC. -/
theorem radiusBoxShrink_line_derivative (i : ι) (z : Y) (t : ℝ) :
    HasDerivAt (fun t'↦radiusBoxShrink X i (z,t')) (z.2 i • boxAxisVector X i) t := by
  have hX : HasDerivAt (fun _ : ℝ↦z.1) (0:X) t := hasDerivAt_const (c:=z.1) (x:=t)
  have hR : HasDerivAt (fun t' : ℝ ↦ fun j : ι ↦ if j=i then t'*z.2 j else z.2 j)
      (z.2 i • Pi.single i (1:ℝ)) t := by
    apply hasDerivAt_pi.mpr
    intro j
    by_cases h : j=i
    · subst j
      simpa only [if_true,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one,id_eq,one_mul] using
        (hasDerivAt_id t).mul_const (z.2 i)
    · simpa only [if_neg h,Pi.smul_apply,Pi.single_eq_of_ne h,smul_zero] using
        hasDerivAt_const (c:=z.2 j) (x:=t)
  have hsm : (z.2 i • boxAxisVector X i : Y)=((0:X),z.2 i • (Pi.single i (1:ℝ) : ι→ℝ)) := by
    apply Prod.ext
    · exact smul_zero _
    · rfl
  rw [hsm]
  exact HasDerivAt.prodMk hX hR
end CannasHarness.Chapter28FiniteRadiusAxisGeometry
