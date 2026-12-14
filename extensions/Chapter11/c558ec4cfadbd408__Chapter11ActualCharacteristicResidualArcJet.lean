import CannasHarness.Chapter11ActualCharacteristicResidualLinearAlgebra
import CannasHarness.Chapter11ActualCharacteristicZeroLocalReduction

/-! Differentiate both actual inverse-chart identities on their
genuine open windows. The replacement derivative has a left inverse;
the derivative of the same zero-coordinate arc solves its literal axis
equation, and the remaining scalar has the actual determinant quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7900000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Set Function Filter
open scoped ContDiff Topology

def actualCharacteristicResidual (W : ActualSurfaceCoord → ActualSurfaceCoord) (i : Fin 2)
    (e : OpenPartialHomeomorph ActualSurfaceCoord ActualSurfaceCoord) (t : ℝ) : ℝ :=
  W (actualCharacteristicZeroArc e i t) (actualCharacteristicOtherCoord i)

theorem actual_characteristic_zero_axis_true_derivative
    (i : Fin 2) (t : ℝ) :
    fderiv ℝ (actualCharacteristicZeroAxis i) t 1 =
      actualSurfaceBasis (actualCharacteristicOtherCoord i) := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (actualSurfaceBasis (actualCharacteristicOtherCoord i))
  have h : HasFDerivAt (actualCharacteristicZeroAxis i) L t := L.hasFDerivAt
  rw [h.fderiv]
  change (1 : ℝ) • actualSurfaceBasis (actualCharacteristicOtherCoord i) = _
  exact one_smul ℝ _

theorem actual_characteristic_zero_arc_forward_and_residual_jets
    (W : ActualSurfaceCoord → ActualSurfaceCoord) (i : Fin 2)
    (e : OpenPartialHomeomorph ActualSurfaceCoord ActualSurfaceCoord)
    (hRep : (e : ActualSurfaceCoord → ActualSurfaceCoord) = actualCharacteristicZeroReplacement W i)
    (hInv : ContDiffOn ℝ ∞ (e.symm : ActualSurfaceCoord → ActualSurfaceCoord) e.target)
    {t : ℝ} (ht : t ∈ actualCharacteristicZeroArcDomain e i)
    (hW : DifferentiableAt ℝ W (actualCharacteristicZeroArc e i t)) :
    let z := actualCharacteristicZeroArc e i t
    let D := fderiv ℝ W z
    let v := fderiv ℝ (actualCharacteristicZeroArc e i) t 1
    D (actualSurfaceBasis i) i ≠ 0 ∧
    actualCharacteristicReplacementLinear D i v =
      actualSurfaceBasis (actualCharacteristicOtherCoord i) ∧
    fderiv ℝ (actualCharacteristicResidual W i e) t 1 = D v (actualCharacteristicOtherCoord i) := by
  let g := actualCharacteristicZeroArc e i
  let z := g t
  let D := fderiv ℝ W z
  let j := actualCharacteristicOtherCoord i
  let L := actualCharacteristicReplacementLinear D i
  let v := fderiv ℝ g t 1
  have hz : z ∈ e.source := e.map_target ht
  have hz' : e z ∈ e.target := e.map_source hz
  have hE : HasFDerivAt (e : ActualSurfaceCoord → ActualSurfaceCoord) L z := by
    rw [hRep]
    exact actual_characteristic_replacement_has_derivative hW i
  have hDiffInv : DifferentiableAt ℝ (e.symm : ActualSurfaceCoord → ActualSurfaceCoord) (e z) :=
    (hInv.contDiffAt (e.open_target.mem_nhds hz')).differentiableAt (by simp)
  have hLeftEvent : ((e.symm : ActualSurfaceCoord → ActualSurfaceCoord) ∘
      (e : ActualSurfaceCoord → ActualSurfaceCoord)) =ᶠ[𝓝 z] (id : ActualSurfaceCoord → ActualSurfaceCoord) := by
    filter_upwards [e.open_source.mem_nhds hz] with p hp
    exact e.left_inv hp
  have hLeft : (fderiv ℝ (e.symm : ActualSurfaceCoord → ActualSurfaceCoord) (e z)).comp L =
      ContinuousLinearMap.id ℝ ActualSurfaceCoord := by
    calc
      _ = fderiv ℝ ((e.symm : ActualSurfaceCoord → ActualSurfaceCoord) ∘
          (e : ActualSurfaceCoord → ActualSurfaceCoord)) z := (hDiffInv.hasFDerivAt.comp z hE).fderiv.symm
      _ = fderiv ℝ (id : ActualSurfaceCoord → ActualSurfaceCoord) z := hLeftEvent.fderiv_eq
      _ = _ := fderiv_id
  have hDiag : D (actualSurfaceBasis i) i ≠ 0 := by
    intro h0
    have hKill : L (actualSurfaceBasis i) = 0 := by
      funext k
      by_cases hk : k = i
      · subst k
        exact (actual_characteristic_replacement_linear_pivot D i _).trans h0
      · change actualCharacteristicReplacementLinear D i (actualSurfaceBasis i) k = 0
        rw [actual_characteristic_replacement_linear_retains D hk,actual_surface_basis_at_coordinate,
          if_neg hk]
    have hContr := congrArg (fun M : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord =>
      M (actualSurfaceBasis i)) hLeft
    change fderiv ℝ (e.symm : ActualSurfaceCoord → ActualSurfaceCoord) (e z)
      (L (actualSurfaceBasis i)) = actualSurfaceBasis i at hContr
    rw [hKill,map_zero] at hContr
    exact actual_surface_any_coordinate_basis_ne_zero i hContr.symm
  have hG : DifferentiableAt ℝ g t :=
    ((actual_characteristic_zero_arc_smooth_on e i hInv).contDiffAt
      ((actual_characteristic_zero_arc_domain_open e i).mem_nhds ht)).differentiableAt (by simp)
  have hAxisEvent : ((e : ActualSurfaceCoord → ActualSurfaceCoord) ∘ g) =ᶠ[𝓝 t]
      actualCharacteristicZeroAxis i := by
    filter_upwards [(actual_characteristic_zero_arc_domain_open e i).mem_nhds ht] with u hu
    exact e.right_inv hu
  have hRight : L.comp (fderiv ℝ g t) = fderiv ℝ (actualCharacteristicZeroAxis i) t := by
    calc
      _ = fderiv ℝ ((e : ActualSurfaceCoord → ActualSurfaceCoord) ∘ g) t :=
        (hE.comp t hG.hasFDerivAt).fderiv.symm
      _ = _ := hAxisEvent.fderiv_eq
  have hAx : L v = actualSurfaceBasis j :=
    (congrArg (fun M : ℝ →L[ℝ] ActualSurfaceCoord => M 1) hRight).trans
      (actual_characteristic_zero_axis_true_derivative i t)
  have hWg : DifferentiableAt ℝ (W ∘ g) t := hW.comp t hG
  have hScalar : fderiv ℝ (actualCharacteristicResidual W i e) t 1 = D v j := by
    change fderiv ℝ (fun t => (W ∘ g) t j) t 1 = _
    rw [fderiv_apply hWg j,fderiv_comp t hW hG]
    rfl
  exact ⟨hDiag,hAx,hScalar⟩

theorem actual_characteristic_residual_det_jet_and_degenerate_kernel
    (W : ActualSurfaceCoord → ActualSurfaceCoord) (i : Fin 2)
    (e : OpenPartialHomeomorph ActualSurfaceCoord ActualSurfaceCoord)
    (hRep : (e : ActualSurfaceCoord → ActualSurfaceCoord) = actualCharacteristicZeroReplacement W i)
    (hInv : ContDiffOn ℝ ∞ (e.symm : ActualSurfaceCoord → ActualSurfaceCoord) e.target)
    {t : ℝ} (ht : t ∈ actualCharacteristicZeroArcDomain e i)
    (hW : DifferentiableAt ℝ W (actualCharacteristicZeroArc e i t)) :
    let D := fderiv ℝ W (actualCharacteristicZeroArc e i t)
    let u := fderiv ℝ (actualCharacteristicZeroArc e i) t 1
    let a := D (actualSurfaceBasis i) i
    let r := fderiv ℝ (actualCharacteristicResidual W i e) t 1
    a ≠ 0 ∧ r = D.det / a ∧ (r ≠ 0 ↔ D.det ≠ 0) ∧
      (0 < r ↔ (0 < D.det ∧ 0 < a) ∨ (D.det < 0 ∧ a < 0)) ∧
      (r = 0 → D.toLinearMap.ker = Submodule.span ℝ {u}) := by
  let D := fderiv ℝ W (actualCharacteristicZeroArc e i t)
  let u := fderiv ℝ (actualCharacteristicZeroArc e i) t 1
  let a := D (actualSurfaceBasis i) i
  let r := fderiv ℝ (actualCharacteristicResidual W i e) t 1
  obtain ⟨hDia,hAxis,hSC⟩ := actual_characteristic_zero_arc_forward_and_residual_jets W i e hRep hInv ht hW
  have ha : a ≠ 0 := hDia
  have hr : r = D.det / a := hSC.trans (actual_characteristic_residual_row_eq_det_div_true_diagonal
    D i u hDia hAxis)
  refine ⟨ha,hr,?_,?_,?_⟩
  · change (r ≠ 0 ↔ D.det ≠ 0)
    rw [hr]
    constructor
    · intro hn hz
      apply hn
      rw [hz,zero_div]
    · exact fun h => div_ne_zero h ha
  · change (0 < r ↔ (0 < D.det ∧ 0 < a) ∨ (D.det < 0 ∧ a < 0))
    rw [hr,div_pos_iff]
  · intro hz
    exact actual_characteristic_residual_flat_kernel_is_axis_tangent D i u hDia hAxis (hSC.symm.trans hz)

#print axioms actual_characteristic_zero_axis_true_derivative
#print axioms actual_characteristic_zero_arc_forward_and_residual_jets
#print axioms actual_characteristic_residual_det_jet_and_degenerate_kernel
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
