import CannasHarness.Chapter10ActualNativePfaffPencil

/-! The true signed spatial field and vertical correction for an
actual contact Pfaff pencil. On its real nondegenerate open locus the
field is smooth and the centre stays fixed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 34000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Filter Function Topology Metric
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10ActualNativePfaffField
open Ch10ActualNativePfaffPencil Ch10GrayNativeContactCoordinates Ch30ActualCircleCoupling
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Spatial" => (E×ℝ)
local notation "G" => (Spatial×ℝ)
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ]ℝ)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ]ℝ)

def actualContactPlaqueField (a b : E→A₁) (q : G) : E :=
  (contactPlaqueCurvature a b q).curryLeft.inverse (-contactPlaqueDifference a b q.1.1)

def actualContactPfaffField (a b : E→A₁) (q : G) : Spatial :=
  let Y := actualContactPlaqueField a b q
  (Y,-contactPlaqueInterpolate a b q.2 q.1.1 ![Y])

theorem actual_contact_field_fixed_center (a b : E→A₁)
    (ha : a 0=0) (hb : b 0=0) (t : ℝ) :
    actualContactPfaffField a b ((0:Spatial),t)=0 := by
  have h : actualContactPlaqueField a b ((0:Spatial),t)=0 := by
    unfold actualContactPlaqueField contactPlaqueDifference
    change (contactPlaqueCurvature a b ((0:Spatial),t)).curryLeft.inverse (-(b 0-a 0))=0
    rw [ha,hb,sub_zero,neg_zero,map_zero]
  unfold actualContactPfaffField
  rw [h]
  change ((0:E), -contactPlaqueInterpolate a b t 0 ![(0:E)])=0
  rw [←unbundleOne_apply,map_zero,neg_zero]
  rfl

variable [FiniteDimensional ℝ E]

theorem actual_contact_plaque_field_contraction (a b : E→A₁)
    {U : Set E} {q : G} (hq : q∈contactPfaffDomain a b U) (v : E) :
    contactPlaqueCurvature a b q ![actualContactPlaqueField a b q,v]=
      -contactPlaqueDifference a b q.1.1 ![v] := by
  let Ω := contactPlaqueCurvature a b q
  have hi := actual_native_curryLeft_invertible Ω hq.2
  change Ω.curryLeft (Ω.curryLeft.inverse (-contactPlaqueDifference a b q.1.1)) ![v]=_
  rw [hi.self_apply_inverse]
  rfl

theorem actual_contact_plaque_delta_null_own_field (a b : E→A₁)
    {U : Set E} {q : G} (hq : q∈contactPfaffDomain a b U) :
    contactPlaqueDifference a b q.1.1 ![actualContactPlaqueField a b q]=0 := by
  let Y := actualContactPlaqueField a b q
  have h := actual_contact_plaque_field_contraction a b hq Y
  have hz : contactPlaqueCurvature a b q ![Y,Y]=0 :=
    (contactPlaqueCurvature a b q).map_eq_zero_of_eq ![Y,Y] (i:=0) (j:=1) rfl (by decide)
  rw [hz] at h
  exact neg_eq_zero.mp h.symm

theorem actual_contact_plaque_field_smooth (a b : E→A₁)
    {U : Set E} (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (actualContactPlaqueField a b) (contactPfaffDomain a b U) := by
  let V := (fun q : G=>q.1.1) ⁻¹' U
  let W := contactPfaffDomain a b U
  let C := ContinuousAlternatingMap.curryLeftLI (𝕜:=ℝ) (E:=E) (F:=ℝ) (n:=1)
  let L : G→(E→L[ℝ]A₁) := fun q=>(contactPlaqueCurvature a b q).curryLeft
  let R : G→A₁ := fun q=>-contactPlaqueDifference a b q.1.1
  have hC : ContDiff ℝ ∞ C :=
    LinearIsometry.contDiff (𝕜:=ℝ) (n:=∞) (E:=A₂) (F:=E→L[ℝ]A₁) C
  have hL : ContDiffOn ℝ ∞ L V :=
    hC.comp_contDiffOn (actual_contact_plaque_curvature_smooth a b hU ha hb)
  have hS : ContDiff ℝ ∞ (fun q : G=>q.1.1) := contDiff_fst.comp contDiff_fst
  have hR : ContDiffOn ℝ ∞ R V :=
    ((hb.sub ha).comp hS.contDiffOn (fun _ h=>h)).neg
  intro q hq
  have hqv : q∈V := hq.1
  have hwv : W⊆V := fun _ z=>z.1
  have hi : (L q).IsInvertible := actual_native_curryLeft_invertible _ hq.2
  have hInvAt : ContDiffAt ℝ ∞ (fun B : E→L[ℝ]A₁=>B.inverse) (L q) :=
    hi.contDiffAt_map_inverse
  exact (hInvAt.comp_contDiffWithinAt q ((hL.mono hwv) q hq)).clm_apply ((hR.mono hwv) q hq)

omit [FiniteDimensional ℝ E] in
theorem actual_contact_interpolate_spatial_smooth (a b : E→A₁)
    {U : Set E} (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (fun q : G=>contactPlaqueInterpolate a b q.2 q.1.1)
      ((fun q : G=>q.1.1) ⁻¹' U) := by
  let W := (fun q : G=>q.1.1) ⁻¹' U
  let S : G→E := fun q=>q.1.1
  let t : G→ℝ := Prod.snd
  have hS : ContDiff ℝ ∞ S := contDiff_fst.comp contDiff_fst
  have ht : ContDiff ℝ ∞ t := contDiff_snd
  have hm : MapsTo S W U := fun _ h=>h
  exact (((contDiff_const (c:=(1:ℝ))).sub ht).contDiffOn.smul (ha.comp hS.contDiffOn hm)).add
    (ht.contDiffOn.smul (hb.comp hS.contDiffOn hm))

theorem actual_contact_pfaff_field_smooth (a b : E→A₁)
    {U : Set E} (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (actualContactPfaffField a b) (contactPfaffDomain a b U) := by
  have hY := actual_contact_plaque_field_smooth a b hU ha hb
  have h₀ : ContDiffOn ℝ ∞ (fun q : G=>contactPlaqueInterpolate a b q.2 q.1.1)
      (contactPfaffDomain a b U) := (actual_contact_interpolate_spatial_smooth a b ha hb).mono
        (fun _ h=>h.1)
  have hL := (unbundleOne (E:=E)).contDiff.comp_contDiffOn h₀
  exact hY.prodMk ((hL.clm_apply hY).neg.congr
    (fun q _=>(unbundleOne_apply (contactPlaqueInterpolate a b q.2 q.1.1)
      (actualContactPlaqueField a b q)).symm ▸ rfl))

#print axioms actual_contact_field_fixed_center
#print axioms actual_contact_plaque_field_contraction
#print axioms actual_contact_plaque_delta_null_own_field
#print axioms actual_contact_pfaff_field_smooth
end CannasHarness.Smooth.Ch10ActualNativePfaffField

