import CannasHarness.Chapter11HoferNativeActualNonlinearBoundaryChart

/-! The actual derivatives of a controlled chart and its inverse
are two-sided inverses on the open chart, and ordinary conjugation
uses these derivatives, not a selected independent matrix. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6600000
set_option synthInstance.maxHeartbeats 470000
noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary

section Operators
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {f : X→Y} {A : X→L[ℝ]Y} {r b : ℝ}

def NativeHoferControlledOpenBallChart.pulledOperator
    (q : NativeHoferControlledOpenBallChart f A r b) (J : Y→Y→L[ℝ]Y) (x : X) : X→L[ℝ]X :=
  (fderiv ℝ q.chart.symm (q.chart x)).comp ((J (q.chart x)).comp (fderiv ℝ q.chart x))

theorem NativeHoferControlledOpenBallChart.derivatives_inverse
    (q : NativeHoferControlledOpenBallChart f A r b) {x : X} (hx : x∈q.chart.source) :
    LeftInverse (fderiv ℝ q.chart.symm (q.chart x)) (fderiv ℝ q.chart x) ∧
      RightInverse (fderiv ℝ q.chart.symm (q.chart x)) (fderiv ℝ q.chart x) := by
  have hy := q.chart.map_source hx
  have hF := ((q.smooth_forward x hx).contDiffAt (q.chart.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hG := ((q.smooth_inverse (q.chart x) hy).contDiffAt (q.chart.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hL : (q.chart.symm ∘ q.chart) =ᶠ[𝓝 x] (id : X→X) := by
    filter_upwards [q.chart.open_source.mem_nhds hx] with y hy'
    exact q.chart.left_inv hy'
  have hR : (q.chart ∘ q.chart.symm) =ᶠ[𝓝 (q.chart x)] (id : Y→Y) := by
    filter_upwards [q.chart.open_target.mem_nhds hy] with y hy'
    exact q.chart.right_inv hy'
  have dL := (hG.hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  have dR := (by
    have hdf : HasFDerivAt q.chart (fderiv ℝ q.chart x) (q.chart.symm (q.chart x)) := by
      rw [q.chart.left_inv hx]
      exact hF.hasFDerivAt
    exact (hdf.comp (q.chart x) hG.hasFDerivAt).fderiv : _)
  have idL := ((hasFDerivAt_id (𝕜:=ℝ) x).congr_of_eventuallyEq hL).fderiv
  have idR := ((hasFDerivAt_id (𝕜:=ℝ) (q.chart x)).congr_of_eventuallyEq hR).fderiv
  constructor
  · intro v
    exact congrArg (fun L : X→L[ℝ]X=>L v) (dL.symm.trans idL)
  · intro v
    exact congrArg (fun L : Y→L[ℝ]Y=>L v) (dR.symm.trans idR)

theorem NativeHoferControlledOpenBallChart.pulledOperator_intertwines
    (q : NativeHoferControlledOpenBallChart f A r b) (J : Y→Y→L[ℝ]Y) {x : X}
    (hx : x∈q.chart.source) (v : X) :
    fderiv ℝ q.chart x (q.pulledOperator J x v)=J (q.chart x) (fderiv ℝ q.chart x v) :=
  (q.derivatives_inverse hx).2 (J (q.chart x) (fderiv ℝ q.chart x v))

theorem NativeHoferControlledOpenBallChart.pulledOperator_square
    (q : NativeHoferControlledOpenBallChart f A r b) (J : Y→Y→L[ℝ]Y) {x : X}
    (hx : x∈q.chart.source) (hJ : ∀ v,J (q.chart x) (J (q.chart x) v)=-v) (v : X) :
    q.pulledOperator J x (q.pulledOperator J x v)=-v := by
  apply (q.derivatives_inverse hx).1.injective
  rw [q.pulledOperator_intertwines J hx,q.pulledOperator_intertwines J hx,hJ,map_neg]

theorem NativeHoferControlledOpenBallChart.pulledOperator_continuousOn
    (q : NativeHoferControlledOpenBallChart f A r b) (J : Y→Y→L[ℝ]Y)
    (hJ : ContinuousOn J q.chart.target) :
    ContinuousOn (q.pulledOperator J) q.chart.source := by
  have h₁ := q.smooth_forward.continuousOn_fderiv_of_isOpen q.chart.open_source (by simp)
  have h₂ := q.smooth_inverse.continuousOn_fderiv_of_isOpen q.chart.open_target (by simp)
  have hq := q.chart.continuousOn
  have hMaps : MapsTo q.chart q.chart.source q.chart.target := fun _ h=>q.chart.map_source h
  exact (h₂.comp hq hMaps).clm_comp ((hJ.comp hq hMaps).clm_comp h₁)

end Operators

section Standard
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The signed standard quarter-turn, real part in the first summand. -/
def nativeHoferBoundaryStandardJ : (V×V)→L[ℝ](V×V) :=
  (-(ContinuousLinearMap.snd ℝ V V)).prod (ContinuousLinearMap.fst ℝ V V)

theorem native_hofer_boundary_standard_J_apply (v : V×V) :
    nativeHoferBoundaryStandardJ v=(-v.2,v.1) := rfl

theorem native_hofer_boundary_standard_J_norm_le :
    ‖(nativeHoferBoundaryStandardJ : (V×V)→L[ℝ](V×V))‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  rw [native_hofer_boundary_standard_J_apply,Prod.norm_mk,Prod.norm_mk,norm_neg,max_comm,one_mul]

end Standard

section Perturbation
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Exact first-order coefficient perturbation. All differences are
operator-norm differences of actual matrices; no derivative of J
is involved. -/
theorem native_hofer_boundary_conjugation_perturbation
    (D A : X→L[ℝ]Y) (G : Y→L[ℝ]X) (C C₀ : Y→L[ℝ]Y) (S : X→L[ℝ]X)
    (hG : LeftInverse G D) (hc : ∀ v,C₀ (A v)=A (S v)) :
    ‖G.comp (C.comp D)-S‖ ≤
      ‖G‖*(‖C-C₀‖*‖D‖+(‖C₀‖+‖S‖)*‖D-A‖) := by
  let L := (C-C₀).comp D
  let M := C₀.comp (D-A)
  let N := (D-A).comp S
  have hEq : G.comp (C.comp D)-S=G.comp ((L+M)-N) := by
    ext v
    change G (C (D v))-S v=G (((C-C₀) (D v)+C₀ ((D-A) v))-(D-A) (S v))
    calc
      _=G (C (D v))-G (D (S v)) := congrArg (fun t : X=>G (C (D v))-t) (hG (S v)).symm
      _=G (C (D v)-D (S v)) := (map_sub G _ _).symm
      _=_ := by
        congr 1
        simp only [sub_apply,map_sub,hc]
        abel
  calc
    _=‖G.comp ((L+M)-N)‖ := congrArg norm hEq
    _≤‖G‖*‖(L+M)-N‖ := G.opNorm_comp_le _
    _≤‖G‖*(‖L‖+‖M‖+‖N‖) := mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le L M) _)) (norm_nonneg _)
    _≤‖G‖*(‖C-C₀‖*‖D‖+‖C₀‖*‖D-A‖+‖D-A‖*‖S‖) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add ((C-C₀).opNorm_comp_le D) (C₀.opNorm_comp_le (D-A)))
        ((D-A).opNorm_comp_le S)) (norm_nonneg _)
    _=‖G‖*(‖C-C₀‖*‖D‖+(‖C₀‖+‖S‖)*‖D-A‖) := by ring

end Perturbation

#print axioms NativeHoferControlledOpenBallChart.derivatives_inverse
#print axioms NativeHoferControlledOpenBallChart.pulledOperator_intertwines
#print axioms NativeHoferControlledOpenBallChart.pulledOperator_square
#print axioms NativeHoferControlledOpenBallChart.pulledOperator_continuousOn
#print axioms native_hofer_boundary_standard_J_norm_le
#print axioms native_hofer_boundary_conjugation_perturbation
end CannasHarness.Smooth.Ch11HoferNativeBoundary
