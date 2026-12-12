import CannasHarness.Chapter10ActualNativePfaffField

/-! The genuine spacetime Pfaff form dz + β_t, with full exterior
differential including the original-time derivative. Both null
equations for the true suspension are derived, not supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 46000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Filter Function Topology Metric ContinuousAlternatingMap
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10ActualSpacetimeContactPfaff
open Ch10ActualNativePfaffPencil Ch10ActualNativePfaffField
open Ch10GrayNativeContactCoordinates Ch30ActualCircleCoupling
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "F" => (E×ℝ)
local notation "G" => (F×ℝ)
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ]ℝ)

private def contactHorizontalProj : G→L[ℝ]E :=
  (ContinuousLinearMap.fst ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ F ℝ)

private def contactVerticalZ : G→L[ℝ]ℝ :=
  (ContinuousLinearMap.snd ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ F ℝ)

def actualContactSpatialPfaff (a b : E→A₁) (t : ℝ) (x : F) : Alt1 F :=
  unbundleOne.symm ((unbundleOne (contactPlaqueInterpolate a b t x.1)).comp
    (ContinuousLinearMap.fst ℝ E ℝ)+ContinuousLinearMap.snd ℝ E ℝ)

def actualContactSpacetimePfaff (a b : E→A₁) (q : G) : Alt1 G :=
  unbundleOne.symm ((unbundleOne (contactPlaqueInterpolate a b q.2 q.1.1)).comp
    (contactHorizontalProj (E:=E))+contactVerticalZ (E:=E))

theorem actual_contact_spatial_pfaff_eval (a b : E→A₁) (t : ℝ) (x v : F) :
    actualContactSpatialPfaff a b t x ![v]=contactPlaqueInterpolate a b t x.1 ![v.1]+v.2 := by
  rw [←unbundleOne_apply]
  unfold actualContactSpatialPfaff
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change unbundleOne (contactPlaqueInterpolate a b t x.1) v.1+v.2=_
  rw [unbundleOne_apply]

theorem actual_contact_spacetime_pfaff_eval (a b : E→A₁) (q v : G) :
    actualContactSpacetimePfaff a b q ![v]=actualContactSpatialPfaff a b q.2 q.1 ![v.1] := by
  rw [←unbundleOne_apply,actual_contact_spatial_pfaff_eval]
  unfold actualContactSpacetimePfaff
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change unbundleOne (contactPlaqueInterpolate a b q.2 q.1.1) v.1.1+v.1.2=_
  rw [unbundleOne_apply]

theorem actual_contact_spacetime_pfaff_smooth (a b : E→A₁)
    {U : Set E} (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (actualContactSpacetimePfaff a b) ((fun q : G=>q.1.1) ⁻¹' U) := by
  let C : Dual E→L[ℝ] Dual G :=
    (ContinuousLinearMap.compL ℝ G E ℝ).flip (contactHorizontalProj (E:=E))
  have h := C.contDiff.comp_contDiffOn ((unbundleOne (E:=E)).contDiff.comp_contDiffOn
    (actual_contact_interpolate_spatial_smooth a b ha hb))
  exact (unbundleOne (E:=G)).symm.contDiff.comp_contDiffOn
    (h.add (contDiffOn_const (c:=contactVerticalZ (E:=E))))

private theorem contact_interpolated_true_covector_deriv (a b : E→A₁) (q u v : G)
    (ha : DifferentiableAt ℝ a q.1.1) (hb : DifferentiableAt ℝ b q.1.1) :
    (fderiv ℝ (fun y=>unbundleOne (actualContactSpacetimePfaff a b y)) q) u v =
      (fderiv ℝ (fun y=>unbundleOne (contactPlaqueInterpolate a b q.2 y)) q.1.1) u.1.1 v.1.1 +
        u.2*contactPlaqueDifference a b q.1.1 ![v.1.1] := by
  let C : Dual E→L[ℝ] Dual G :=
    (ContinuousLinearMap.compL ℝ G E ℝ).flip (contactHorizontalProj (E:=E))
  let T := ContinuousLinearMap.snd ℝ F ℝ
  let J := contactHorizontalProj (E:=E)
  let Z := contactVerticalZ (E:=E)
  let A : E→Dual E := fun x=>unbundleOne (a x)
  let B : E→Dual E := fun x=>unbundleOne (b x)
  let L : E→L[ℝ]Dual E := fderiv ℝ A q.1.1
  let M : E→L[ℝ]Dual E := fderiv ℝ B q.1.1
  have hA : HasFDerivAt A L q.1.1 :=
    (((unbundleOne (E:=E)).differentiable.differentiableAt).comp q.1.1 ha).hasFDerivAt
  have hB : HasFDerivAt B M q.1.1 :=
    (((unbundleOne (E:=E)).differentiable.differentiableAt).comp q.1.1 hb).hasFDerivAt
  have hAq : HasFDerivAt (fun y : G=>A y.1.1) (L.comp J) q := by
    have h := (show HasFDerivAt A L (J q) from hA).comp q (J.hasFDerivAt (x:=q))
    exact h
  have hBq : HasFDerivAt (fun y : G=>B y.1.1) (M.comp J) q := by
    have h := (show HasFDerivAt B M (J q) from hB).comp q (J.hasFDerivAt (x:=q))
    exact h
  have ht : HasFDerivAt (fun y : G=>y.2) T q := T.hasFDerivAt
  have h1t : HasFDerivAt (fun y : G=>1-y.2) (-T) q := ht.const_sub 1
  have hD := (h1t.smul hAq).add (ht.smul hBq)
  have he : (fun y=>unbundleOne (actualContactSpacetimePfaff a b y))=
      (fun y : G=>C ((1-y.2)•A y.1.1+y.2•B y.1.1)+Z) := by
    funext y
    unfold actualContactSpacetimePfaff contactPlaqueInterpolate
    simp only [ContinuousLinearEquiv.apply_symm_apply,map_add,map_smul]
    rfl
  have hC := (C.hasFDerivAt.comp q hD).add (hasFDerivAt_const Z q)
  have he' : (fun y=>unbundleOne (contactPlaqueInterpolate a b q.2 y))=
      (fun y : E=>(1-q.2)•A y+q.2•B y) := by
    funext y
    unfold contactPlaqueInterpolate
    simp only [map_add,map_smul,A,B]
  have hD' := (hA.const_smul (1-q.2)).add (hB.const_smul q.2)
  have hCeq := hC.fderiv
  have hDeq := hD'.fderiv
  change fderiv ℝ (fun y : G=>C ((1-y.2)•A y.1.1+y.2•B y.1.1)+Z) q=_ at hCeq
  change fderiv ℝ (fun y : E=>(1-q.2)•A y+q.2•B y) q.1.1=_ at hDeq
  rw [he,he',hCeq,hDeq]
  rw [←unbundleOne_apply,contactPlaqueDifference,map_sub,_root_.sub_apply]
  change
    (1-q.2)*(L u.1.1 v.1.1)+(-u.2)*(A q.1.1 v.1.1) +
      (q.2*(M u.1.1 v.1.1)+u.2*(B q.1.1 v.1.1)) + 0 =
    ((1-q.2)*(L u.1.1 v.1.1)+q.2*(M u.1.1 v.1.1)) +
      u.2*(B q.1.1 v.1.1-A q.1.1 v.1.1)
  ring

theorem actual_spacetime_pfaff_exterior_formula (a b : E→A₁) (q u v : G)
    (ha : DifferentiableAt ℝ a q.1.1) (hb : DifferentiableAt ℝ b q.1.1) :
    extDeriv (actualContactSpacetimePfaff a b) q ![u,v] =
      contactPlaqueCurvature a b q ![u.1.1,v.1.1] +
        u.2*contactPlaqueDifference a b q.1.1 ![v.1.1] -
        v.2*contactPlaqueDifference a b q.1.1 ![u.1.1] := by
  let C : Dual E→L[ℝ] Dual G :=
    (ContinuousLinearMap.compL ℝ G E ℝ).flip (contactHorizontalProj (E:=E))
  let A : G→Dual E := fun z=>unbundleOne (a z.1.1)
  let B : G→Dual E := fun z=>unbundleOne (b z.1.1)
  have hJ : DifferentiableAt ℝ (fun z : G=>z.1.1) q :=
    (contactHorizontalProj (E:=E)).differentiableAt
  have hD (c : E→A₁) (hc : DifferentiableAt ℝ c q.1.1) :
      DifferentiableAt ℝ (fun z : G=>unbundleOne (c z.1.1)) q :=
    ((unbundleOne (E:=E)).differentiable.differentiableAt).comp q (hc.comp q hJ)
  have ht (x : G) : DifferentiableAt ℝ (fun z : G=>z.2) x := differentiableAt_snd
  have hF : DifferentiableAt ℝ (fun z : G=>(1-z.2)•A z+z.2•B z) q :=
    (((differentiableAt_const 1).sub (ht q)).smul (hD a ha)).add ((ht q).smul (hD b hb))
  have hG : DifferentiableAt ℝ (actualContactSpacetimePfaff a b) q := by
    apply ((unbundleOne (E:=G)).symm.differentiable.differentiableAt).comp q
    change DifferentiableAt ℝ
      (fun z : G=> C (unbundleOne (contactPlaqueInterpolate a b z.2 z.1.1))+contactVerticalZ (E:=E)) q
    simp only [contactPlaqueInterpolate,map_add,map_smul]
    exact (C.differentiableAt.comp q hF).add (differentiableAt_const _)
  have hP : DifferentiableAt ℝ (contactPlaqueInterpolate a b q.2) q.1.1 :=
    (ha.const_smul (1-q.2)).add (hb.const_smul q.2)
  rw [←dCoordinate_unbundleOne_eq_extDeriv _ hG,
    show contactPlaqueCurvature a b q=
      extDeriv (contactPlaqueInterpolate a b q.2) q.1.1 from rfl,
    ←dCoordinate_unbundleOne_eq_extDeriv _ hP]
  change
    fderiv ℝ (fun y=>unbundleOne (actualContactSpacetimePfaff a b y)) q u v -
      fderiv ℝ (fun y=>unbundleOne (actualContactSpacetimePfaff a b y)) q v u = _
  rw [contact_interpolated_true_covector_deriv a b q u v ha hb,
    contact_interpolated_true_covector_deriv a b q v u ha hb]
  unfold dCoordinate
  simp only [_root_.sub_apply,ContinuousLinearMap.flip_apply]
  ring

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem actual_contact_pfaff_null_on_suspension (a b : E→A₁) (q : G) :
    actualContactSpacetimePfaff a b q ![(actualContactPfaffField a b q,1)]=0 := by
  rw [actual_contact_spacetime_pfaff_eval,actual_contact_spatial_pfaff_eval]
  change
    contactPlaqueInterpolate a b q.2 q.1.1 ![actualContactPlaqueField a b q] +
      (-contactPlaqueInterpolate a b q.2 q.1.1 ![actualContactPlaqueField a b q])=0
  exact add_neg_cancel _

theorem actual_contact_exterior_null_on_suspension (a b : E→A₁)
    {U : Set E} (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    {q : G} (hq : q∈contactPfaffDomain a b U) (v : G) :
    extDeriv (actualContactSpacetimePfaff a b) q ![(actualContactPfaffField a b q,1),v]=0 := by
  rw [actual_spacetime_pfaff_exterior_formula a b q _ _
    ((ha.contDiffAt (hU.mem_nhds hq.1)).differentiableAt (by simp))
    ((hb.contDiffAt (hU.mem_nhds hq.1)).differentiableAt (by simp))]
  change contactPlaqueCurvature a b q ![actualContactPlaqueField a b q,v.1.1] +
    1*contactPlaqueDifference a b q.1.1 ![v.1.1] -
      v.2*contactPlaqueDifference a b q.1.1 ![actualContactPlaqueField a b q] = 0
  rw [actual_contact_plaque_field_contraction a b hq,actual_contact_plaque_delta_null_own_field a b hq]
  simp

#print axioms actual_contact_spacetime_pfaff_smooth
#print axioms actual_spacetime_pfaff_exterior_formula
#print axioms actual_contact_pfaff_null_on_suspension
#print axioms actual_contact_exterior_null_on_suspension
end CannasHarness.Smooth.Ch10ActualSpacetimeContactPfaff

