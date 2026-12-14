import CannasHarness.Chapter11ActualCharacteristicZeroChartAlgebra
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! A genuine local inverse for replacing one coordinate by one
component of a real surface field. The zero set of both components
is exactly the remaining scalar zero set on a genuine coordinate arc.
The full zero is isolated only under the separate full determinant test. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7700000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Set Function Filter
open scoped ContDiff Topology

theorem actual_characteristic_local_replacement_has_true_smooth_chart
    {W : ActualSurfaceCoord → ActualSurfaceCoord} {U : Set ActualSurfaceCoord}
    (hU : IsOpen U) (hW : ContDiffOn ℝ ∞ W U)
    {x : ActualSurfaceCoord} (hx : x ∈ U) (i : Fin 2)
    (hDiag : fderiv ℝ W x (actualSurfaceBasis i) i ≠ 0) :
    ∃ e : OpenPartialHomeomorph ActualSurfaceCoord ActualSurfaceCoord,
      x ∈ e.source ∧ e.source ⊆ U ∧
      (e : ActualSurfaceCoord → ActualSurfaceCoord) = actualCharacteristicZeroReplacement W i ∧
      ContDiffOn ℝ ∞ (e : ActualSurfaceCoord → ActualSurfaceCoord) e.source ∧
      ContDiffOn ℝ ∞ (e.symm : ActualSurfaceCoord → ActualSurfaceCoord) e.target := by
  let F := actualCharacteristicZeroReplacement W i
  have hF : ContDiffOn ℝ ∞ F U := actual_characteristic_replacement_smooth_on hW i
  have hd : ContDiffAt ℝ ∞ F x := hF.contDiffAt (hU.mem_nhds hx)
  have hDiff : DifferentiableAt ℝ W x := (hW.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  let L := actualCharacteristicReplacementLinearEquiv (fderiv ℝ W x) i hDiag
  have hL : HasFDerivAt F (L : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord) x := by
    rw [show (L : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord) =
      actualCharacteristicReplacementLinear (fderiv ℝ W x) i from
        actual_characteristic_replacement_linear_equiv_coe _ i hDiag]
    exact actual_characteristic_replacement_has_derivative hDiff i
  let e := hd.toOpenPartialHomeomorph F hL (by simp)
  have he : x ∈ e.source := hd.mem_toOpenPartialHomeomorph_source hL (by simp)
  let S := U ∩ {p | fderiv ℝ W p (actualSurfaceBasis i) i ≠ 0}
  have hDf : ContDiffOn ℝ ∞ (fun p => fderiv ℝ W p (actualSurfaceBasis i)) U :=
    (hW.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hDiagSmooth : ContDiffOn ℝ ∞ (fun p => fderiv ℝ W p (actualSurfaceBasis i) i) U :=
    (contDiff_apply ℝ ℝ i).comp_contDiffOn hDf
  have hS : IsOpen S := by
    change IsOpen (U ∩ ((fun p => fderiv ℝ W p (actualSurfaceBasis i) i) ⁻¹' ({0}ᶜ : Set ℝ)))
    exact hDiagSmooth.continuousOn.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  let E := e.restrOpen S hS
  have hE : E.source ⊆ U := fun _ h => h.2.1
  refine ⟨E,⟨he,hx,hDiag⟩,hE,rfl,hF.mono hE,?_⟩
  intro y hy
  have hz := E.map_target hy
  have hzU : E.symm y ∈ U := hE hz
  have hzDiag : fderiv ℝ W (E.symm y) (actualSurfaceBasis i) i ≠ 0 := hz.2.2
  let M := actualCharacteristicReplacementLinearEquiv (fderiv ℝ W (E.symm y)) i hzDiag
  have hzDiff := (hW.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
  have hM : HasFDerivAt E (M : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord) (E.symm y) := by
    rw [show (M : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord) =
      actualCharacteristicReplacementLinear (fderiv ℝ W (E.symm y)) i from
        actual_characteristic_replacement_linear_equiv_coe _ i hzDiag]
    exact actual_characteristic_replacement_has_derivative hzDiff i
  exact (E.contDiffAt_symm hy hM (hF.contDiffAt (hU.mem_nhds hzU))).contDiffWithinAt

def actualCharacteristicZeroArcDomain
    (e : OpenPartialHomeomorph ActualSurfaceCoord ActualSurfaceCoord) (i : Fin 2) : Set ℝ :=
  actualCharacteristicZeroAxis i ⁻¹' e.target

def actualCharacteristicZeroArc
    (e : OpenPartialHomeomorph ActualSurfaceCoord ActualSurfaceCoord) (i : Fin 2) (t : ℝ) :
    ActualSurfaceCoord :=
  e.symm (actualCharacteristicZeroAxis i t)

theorem actual_characteristic_zero_arc_domain_open
    (e : OpenPartialHomeomorph ActualSurfaceCoord ActualSurfaceCoord) (i : Fin 2) :
    IsOpen (actualCharacteristicZeroArcDomain e i) :=
  e.open_target.preimage (continuous_id.smul continuous_const)

theorem actual_characteristic_zero_arc_smooth_on
    (e : OpenPartialHomeomorph ActualSurfaceCoord ActualSurfaceCoord) (i : Fin 2)
    (hInv : ContDiffOn ℝ ∞ (e.symm : ActualSurfaceCoord → ActualSurfaceCoord) e.target) :
    ContDiffOn ℝ ∞ (actualCharacteristicZeroArc e i) (actualCharacteristicZeroArcDomain e i) :=
  hInv.comp ((contDiff_id.smul contDiff_const).contDiffOn) (fun _ ht => ht)

theorem actual_characteristic_zero_arc_has_literal_coordinates
    (W : ActualSurfaceCoord → ActualSurfaceCoord) (i : Fin 2)
    (e : OpenPartialHomeomorph ActualSurfaceCoord ActualSurfaceCoord)
    (hRep : (e : ActualSurfaceCoord → ActualSurfaceCoord) = actualCharacteristicZeroReplacement W i)
    (t : ℝ) (ht : t ∈ actualCharacteristicZeroArcDomain e i) :
    actualCharacteristicZeroArc e i t ∈ e.source ∧
      W (actualCharacteristicZeroArc e i t) i = 0 ∧
      actualCharacteristicZeroArc e i t (actualCharacteristicOtherCoord i) = t := by
  let v := actualCharacteristicZeroArc e i t
  have he : e v = actualCharacteristicZeroAxis i t := e.right_inv ht
  rw [congrFun hRep v] at he
  have h₀ := congrArg (fun v : ActualSurfaceCoord => v i) he
  have h₁ := congrArg (fun v : ActualSurfaceCoord => v (actualCharacteristicOtherCoord i)) he
  change actualCharacteristicZeroReplacement W i v i = actualCharacteristicZeroAxis i t i at h₀
  change actualCharacteristicZeroReplacement W i v (actualCharacteristicOtherCoord i) =
    actualCharacteristicZeroAxis i t (actualCharacteristicOtherCoord i) at h₁
  rw [actual_characteristic_zero_replacement_pivot,actual_characteristic_zero_axis_pivot] at h₀
  rw [actual_characteristic_zero_replacement_retains W (actual_characteristic_other_coord_ne i),
    actual_characteristic_zero_axis_retained] at h₁
  exact ⟨e.map_target ht,h₀,h₁⟩

theorem actual_characteristic_zero_arc_contains_every_true_component_zero
    (W : ActualSurfaceCoord → ActualSurfaceCoord) (i : Fin 2)
    (e : OpenPartialHomeomorph ActualSurfaceCoord ActualSurfaceCoord)
    (hRep : (e : ActualSurfaceCoord → ActualSurfaceCoord) = actualCharacteristicZeroReplacement W i)
    {v : ActualSurfaceCoord} (hv : v ∈ e.source) (hZero : W v i = 0) :
    v (actualCharacteristicOtherCoord i) ∈ actualCharacteristicZeroArcDomain e i ∧
      actualCharacteristicZeroArc e i (v (actualCharacteristicOtherCoord i)) = v := by
  have h₀ : e v i = 0 := by
    rw [congrFun hRep v,actual_characteristic_zero_replacement_pivot,hZero]
  have h₁ : e v (actualCharacteristicOtherCoord i) = v (actualCharacteristicOtherCoord i) := by
    rw [congrFun hRep v,actual_characteristic_zero_replacement_retains W (actual_characteristic_other_coord_ne i)]
  have ha := actual_characteristic_zero_axis_reconstruct i (e v) h₀
  rw [h₁] at ha
  constructor
  · change actualCharacteristicZeroAxis i (v (actualCharacteristicOtherCoord i)) ∈ e.target
    rw [ha]
    exact e.map_source hv
  · rw [actualCharacteristicZeroArc,ha,e.left_inv hv]

theorem actual_characteristic_zero_arc_injective_on
    (W : ActualSurfaceCoord → ActualSurfaceCoord) (i : Fin 2)
    (e : OpenPartialHomeomorph ActualSurfaceCoord ActualSurfaceCoord)
    (hRep : (e : ActualSurfaceCoord → ActualSurfaceCoord) = actualCharacteristicZeroReplacement W i) :
    InjOn (actualCharacteristicZeroArc e i) (actualCharacteristicZeroArcDomain e i) := by
  intro a ha b hb h
  have h₀ := (actual_characteristic_zero_arc_has_literal_coordinates W i e hRep a ha).2.2
  have h₁ := (actual_characteristic_zero_arc_has_literal_coordinates W i e hRep b hb).2.2
  exact h₀.symm.trans ((congrArg (fun v : ActualSurfaceCoord => v (actualCharacteristicOtherCoord i)) h).trans h₁)

theorem actual_characteristic_zero_arc_velocity_nonzero
    (W : ActualSurfaceCoord → ActualSurfaceCoord) (i : Fin 2)
    (e : OpenPartialHomeomorph ActualSurfaceCoord ActualSurfaceCoord)
    (hRep : (e : ActualSurfaceCoord → ActualSurfaceCoord) = actualCharacteristicZeroReplacement W i)
    (hInv : ContDiffOn ℝ ∞ (e.symm : ActualSurfaceCoord → ActualSurfaceCoord) e.target)
    {t : ℝ} (ht : t ∈ actualCharacteristicZeroArcDomain e i) :
    fderiv ℝ (actualCharacteristicZeroArc e i) t 1 ≠ 0 := by
  let g := actualCharacteristicZeroArc e i
  let j := actualCharacteristicOtherCoord i
  have hNeigh := (actual_characteristic_zero_arc_domain_open e i).mem_nhds ht
  have hDiff : DifferentiableAt ℝ g t :=
    ((actual_characteristic_zero_arc_smooth_on e i hInv).contDiffAt hNeigh).differentiableAt (by simp)
  have hId : (fun y => g y j) =ᶠ[𝓝 t] (id : ℝ → ℝ) := by
    filter_upwards [hNeigh] with y hy
    exact (actual_characteristic_zero_arc_has_literal_coordinates W i e hRep y hy).2.2
  have he := hId.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_apply hDiff j, fderiv_id] at he
  have h := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) he
  change fderiv ℝ g t 1 j = 1 at h
  intro hz
  change fderiv ℝ g t 1 = 0 at hz
  rw [hz] at h
  exact zero_ne_one h

theorem actual_characteristic_zero_set_is_true_scalar_arc_image
    (W : ActualSurfaceCoord → ActualSurfaceCoord) (i : Fin 2)
    (e : OpenPartialHomeomorph ActualSurfaceCoord ActualSurfaceCoord)
    (hRep : (e : ActualSurfaceCoord → ActualSurfaceCoord) = actualCharacteristicZeroReplacement W i) :
    {v | v ∈ e.source ∧ W v = 0} = (actualCharacteristicZeroArc e i) ''
      {t | t ∈ actualCharacteristicZeroArcDomain e i ∧
        W (actualCharacteristicZeroArc e i t) (actualCharacteristicOtherCoord i) = 0} := by
  ext v
  constructor
  · rintro ⟨hv,hw⟩
    have h₀ : W v i = 0 := congrArg (fun z : ActualSurfaceCoord => z i) hw
    obtain ⟨ht,he⟩ := actual_characteristic_zero_arc_contains_every_true_component_zero W i e hRep hv h₀
    refine ⟨v (actualCharacteristicOtherCoord i),⟨ht,?_⟩,he⟩
    rw [he,hw]
    rfl
  · rintro ⟨t,⟨ht,hRet⟩,rfl⟩
    obtain ⟨hs,hPivot,_⟩ := actual_characteristic_zero_arc_has_literal_coordinates W i e hRep t ht
    refine ⟨hs,?_⟩
    funext j
    by_cases hj : j = i
    · subst j
      exact hPivot
    · rw [actual_characteristic_other_coord_unique hj]
      exact hRet

theorem actual_surface_characteristic_det_nonzero_zero_is_locally_unique
    {W : ActualSurfaceCoord → ActualSurfaceCoord} {x : ActualSurfaceCoord}
    (hW : ContDiffAt ℝ ∞ W x) (hZero : W x = 0) (hDet : (fderiv ℝ W x).det ≠ 0) :
    ∃ S : Set ActualSurfaceCoord, IsOpen S ∧ x ∈ S ∧ ∀ y ∈ S, W y = 0 ↔ y = x := by
  let D := fderiv ℝ W x
  let L := D.toContinuousLinearEquivOfDetNeZero hDet
  have hL : HasFDerivAt W (L : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord) x := by
    rw [show (L : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord) = D from
      D.coe_toContinuousLinearEquivOfDetNeZero hDet]
    exact (hW.differentiableAt (by simp)).hasFDerivAt
  let E := hW.toOpenPartialHomeomorph W hL (by simp)
  have hx : x ∈ E.source := hW.mem_toOpenPartialHomeomorph_source hL (by simp)
  refine ⟨E.source,E.open_source,hx,?_⟩
  intro y hy
  constructor
  · intro hz
    apply E.injOn hy hx
    exact hz.trans hZero.symm
  · intro h
    rw [h,hZero]

#print axioms actual_characteristic_local_replacement_has_true_smooth_chart
#print axioms actual_characteristic_zero_arc_smooth_on
#print axioms actual_characteristic_zero_arc_has_literal_coordinates
#print axioms actual_characteristic_zero_arc_injective_on
#print axioms actual_characteristic_zero_arc_velocity_nonzero
#print axioms actual_characteristic_zero_set_is_true_scalar_arc_image
#print axioms actual_surface_characteristic_det_nonzero_zero_is_locally_unique
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
