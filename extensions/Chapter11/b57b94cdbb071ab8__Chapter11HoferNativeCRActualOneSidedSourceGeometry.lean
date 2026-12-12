import CannasHarness.Chapter11HoferNativeCRBilinearSourceCalculus

/-! Keep each actual open side distinct. The literal reflected
forcing is the chosen branch's true target Jacobian applied twice,
and the normal variation of that Jacobian uses actual D²C and Q₀. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17300000
set_option synthInstance.maxHeartbeats 990000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "D" => W→L[ℝ]O

def nativeHoferCRLocalOpenSide (p : P) (γ : ℝ) (pos : Bool) : Set P :=
  ball p γ∩{z | if pos then 0<z.1 else z.1<0}

def nativeHoferCRTargetSide (C : W→O) (pos : Bool) : W→O :=
  if pos then nativeHoferCRRightTargetCoefficient C else C

def nativeHoferCRSideJacobian (C : W→O) (f : P→W) (pos : Bool) (z : P) : D :=
  fderiv ℝ (nativeHoferCRTargetSide C pos) (f z)

def nativeHoferCRSideNormalForcing (C : W→O) (f : P→W) (H : Fin 2→Fin 2→P→W)
    (pos : Bool) (i : Fin 2) (z : P) : W :=
  let Q := nativeHoferCRWeakFirst f
  let C' := nativeHoferCRTargetSide C pos
  let J := fderiv ℝ C' (f z)
  let dJ := fderiv ℝ (fderiv ℝ C') (f z) (Q 0 z)
  dJ (Q i z) (Q 0 z)+J (H i 0 z) (Q 0 z)+J (Q i z) (H 0 0 z)

theorem native_hofer_CR_open_sided_ball_isOpen (p : P) (γ : ℝ) (b : Bool) :
    IsOpen (nativeHoferCRLocalOpenSide p γ b) := by
  cases b
  · exact isOpen_ball.inter (isOpen_lt continuous_fst continuous_const)
  · exact isOpen_ball.inter (isOpen_lt continuous_const continuous_fst)

theorem native_hofer_CR_open_sided_ball_nonempty (p : P) (hp : p.1=0) (γ : ℝ) (hγ : 0<γ) (b : Bool) :
    (nativeHoferCRLocalOpenSide p γ b).Nonempty := by
  have hIn (x : ℝ) (hx : ‖x‖<γ) : (p.1+x,p.2)∈ball p γ := by
    rw [mem_ball,dist_eq_norm]
    change ‖(p.1+x-p.1,p.2-p.2)‖<γ
    rw [show p.1+x-p.1=x by ring,sub_self,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    exact hx
  have hpPos : ‖γ/2‖<γ := by rw [Real.norm_eq_abs,abs_of_pos (half_pos hγ)]; exact half_lt_self hγ
  cases b
  · refine ⟨(p.1+ -(γ/2),p.2),hIn _ (by rw [norm_neg]; exact hpPos),?_⟩
    change p.1+ -(γ/2)<0
    linarith
  · refine ⟨(p.1+γ/2,p.2),hIn _ hpPos,?_⟩
    change 0<p.1+γ/2
    linarith

theorem native_hofer_CR_target_side_C2 (C : W→O) (r : ℝ) (b : Bool)
    (hC : ContDiffOn ℝ 2 C (ball (0:W) r)) :
    ContDiffOn ℝ 2 (nativeHoferCRTargetSide C b) (ball (0:W) r) := by
  cases b
  · exact hC
  · exact native_hofer_CR_right_target_C2 C r hC

theorem native_hofer_CR_actual_one_sided_source_value
    (C : W→O) (v : P→W) (r : ℝ) (p : P) (γ : ℝ) (b : Bool)
    (hC : ContDiffOn ℝ 2 C (ball (0:W) r)) (z : P) (hz : z∈nativeHoferCRLocalOpenSide p γ b)
    (hzF : nativeHoferEvenOddExtension v z∈ball (0:W) r)
    (hf : DifferentiableAt ℝ (nativeHoferEvenOddExtension v) z) (i : Fin 2) :
    let f := nativeHoferEvenOddExtension v
    let Q := nativeHoferCRWeakFirst f
    nativeHoferReflectedCoefficientWeakPartial C v (nativeHoferCRWeakAxis i) z (Q 0 z)=
      nativeHoferCRBilinearSourceValue (nativeHoferCRSideJacobian C f b) (Q i) (Q 0) z := by
  have hCh := native_hofer_CR_actual_weak_source_branch_chain C v r hC z hzF hf i
  dsimp only at hCh ⊢
  cases b
  · have hn : z.1<0 := hz.2
    change _=fderiv ℝ C (nativeHoferEvenOddExtension v z) (nativeHoferCRWeakFirst (nativeHoferEvenOddExtension v) i z)
      (nativeHoferCRWeakFirst (nativeHoferEvenOddExtension v) 0 z)
    simpa only [nativeHoferCRTargetBranchJacobian,if_pos hn.le] using hCh
  · have hp : 0<z.1 := hz.2
    change _=fderiv ℝ (nativeHoferCRRightTargetCoefficient C) (nativeHoferEvenOddExtension v z)
      (nativeHoferCRWeakFirst (nativeHoferEvenOddExtension v) i z)
      (nativeHoferCRWeakFirst (nativeHoferEvenOddExtension v) 0 z)
    simpa only [nativeHoferCRTargetBranchJacobian,if_neg hp.not_ge] using hCh

theorem native_hofer_CR_actual_side_jacobian_normal_chain
    (C : W→O) (f : P→W) (r : ℝ) (b : Bool)
    (hC : ContDiffOn ℝ 2 C (ball (0:W) r)) (z : P)
    (hz : f z∈ball (0:W) r) (hF : DifferentiableAt ℝ f z) :
    fderiv ℝ (nativeHoferCRSideJacobian C f b) z domainS=
      fderiv ℝ (fderiv ℝ (nativeHoferCRTargetSide C b)) (f z) (nativeHoferCRWeakFirst f 0 z) := by
  let C' := nativeHoferCRTargetSide C b
  have hB : ContDiffOn ℝ 1 (fderiv ℝ C') (ball (0:W) r) :=
    (native_hofer_CR_target_side_C2 C r b hC).fderiv_of_isOpen isOpen_ball (by norm_num)
  have hD : DifferentiableAt ℝ (fderiv ℝ C') (f z) :=
    ((hB (f z) hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
  have hh := fderiv_comp (𝕜:=ℝ) (f:=f) (g:=fderiv ℝ C') z hD hF
  exact congrArg (fun A : P→L[ℝ]D=>A domainS) hh

#print axioms native_hofer_CR_open_sided_ball_isOpen
#print axioms native_hofer_CR_open_sided_ball_nonempty
#print axioms native_hofer_CR_actual_one_sided_source_value
#print axioms native_hofer_CR_actual_side_jacobian_normal_chain
end CannasHarness.Smooth.Ch11HoferNativeBoundary
