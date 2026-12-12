import CannasHarness.Chapter10GrayNativeContactCoordinates
import CannasHarness.Chapter07ActualFamilyNondegenerateCollar

/-! The actual affine pencil joining the two transverse one-forms,
its genuinely open spatial/time nondegenerate locus and the signed
native contraction on that locus. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 34000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Filter Function Topology Metric ContinuousAlternatingMap
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch10ActualNativePfaffPencil
open Ch10GrayNativeContactCoordinates Ch07ActualFamilyNondegenerateCollar
open Ch30ActualCircleCoupling
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "F" => (E×ℝ)
local notation "G" => (F×ℝ)
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ]ℝ)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ]ℝ)

def contactPlaqueDifference (a b : E→A₁) (x : E) : A₁ := b x-a x

def contactPlaqueInterpolate (a b : E→A₁) (t : ℝ) (x : E) : A₁ :=
  (1-t)•a x+t•b x

def contactPlaqueCurvature (a b : E→A₁) (q : G) : A₂ :=
  extDeriv (contactPlaqueInterpolate a b q.2) q.1.1

def contactPfaffDomain (a b : E→A₁) (U : Set E) : Set G :=
  {q | q.1.1∈U ∧ actualNativeLeftNondegenerate (contactPlaqueCurvature a b q)}

@[simp] theorem contact_plaque_interpolate_zero (a b : E→A₁) (x : E) :
    contactPlaqueInterpolate a b 0 x=a x := by simp [contactPlaqueInterpolate]

@[simp] theorem contact_plaque_interpolate_one (a b : E→A₁) (x : E) :
    contactPlaqueInterpolate a b 1 x=b x := by simp [contactPlaqueInterpolate]

theorem actual_contact_plaque_curvature_formula (a b : E→A₁) (q : G)
    (ha : DifferentiableAt ℝ a q.1.1) (hb : DifferentiableAt ℝ b q.1.1) :
    contactPlaqueCurvature a b q=(1-q.2)•extDeriv a q.1.1+q.2•extDeriv b q.1.1 := by
  unfold contactPlaqueCurvature contactPlaqueInterpolate
  change extDeriv (((1-q.2)•a)+q.2•b) q.1.1=_
  rw [extDeriv_add (ha.const_smul (1-q.2)) (hb.const_smul q.2),extDeriv_smul,extDeriv_smul]

private theorem actual_exterior_one_contDiffOn {U : Set E} (hU : IsOpen U)
    (a : E→A₁) (ha : ContDiffOn ℝ ∞ a U) : ContDiffOn ℝ ∞ (extDeriv a) U := by
  letI : NormedAddCommGroup (E→L[ℝ]A₁) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (E→L[ℝ]A₁) := ContinuousLinearMap.toNormedSpace
  have hJ := ha.fderivWithin hU.uniqueDiffOn (by rw [ENat.coe_top_add_one])
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ a) U :=
    hJ.congr (fun x hx=>(fderivWithin_of_mem_nhds (hU.mem_nhds hx)).symm)
  exact (alternatizeUncurryFinCLM ℝ E ℝ (n:=1)).contDiff.comp_contDiffOn hD

theorem actual_contact_plaque_curvature_smooth (a b : E→A₁)
    {U : Set E} (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (contactPlaqueCurvature a b) ((fun q : G=>q.1.1) ⁻¹' U) := by
  let W := (fun q : G=>q.1.1) ⁻¹' U
  let S : G→E := fun q=>q.1.1
  let t : G→ℝ := Prod.snd
  have hS : ContDiff ℝ ∞ S := contDiff_fst.comp contDiff_fst
  have ht : ContDiff ℝ ∞ t := contDiff_snd
  have hmap : MapsTo S W U := fun _ hx=>hx
  have hA := (actual_exterior_one_contDiffOn hU a ha).comp hS.contDiffOn hmap
  have hB := (actual_exterior_one_contDiffOn hU b hb).comp hS.contDiffOn hmap
  have h := ((contDiff_const (c:=(1:ℝ))).sub ht).contDiffOn.smul hA
    |>.add (ht.contDiffOn.smul hB)
  exact h.congr (fun q hq=>actual_contact_plaque_curvature_formula a b q
    ((ha.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
    ((hb.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)))

variable [FiniteDimensional ℝ E]

theorem actual_contact_pfaff_domain_open (a b : E→A₁)
    {U : Set E} (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    IsOpen (contactPfaffDomain a b U) := by
  let S : G→E := fun q=>q.1.1
  let V : Set G := S ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_fst.comp continuous_fst)
  have hΩ := (actual_contact_plaque_curvature_smooth a b hU ha hb).continuousOn
  have hC : IsOpen {w : A₂ | actualNativeLeftNondegenerate w} := family_form_left_nondegenerate_open
  exact hΩ.isOpen_inter_preimage hV hC

omit [FiniteDimensional ℝ E] in
theorem actual_contact_pfaff_domain_center (a b : E→A₁)
    {U : Set E} (hU : IsOpen U) (h0 : (0:E)∈U)
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (hSame : extDeriv a 0=extDeriv b 0)
    (hN : actualNativeLeftNondegenerate (extDeriv a 0)) (t : ℝ) :
    ((0:F),t)∈contactPfaffDomain a b U := by
  refine ⟨h0,?_⟩
  have h := actual_contact_plaque_curvature_formula a b ((0:F),t)
    ((ha.contDiffAt (hU.mem_nhds h0)).differentiableAt (by simp))
    ((hb.contDiffAt (hU.mem_nhds h0)).differentiableAt (by simp))
  change contactPlaqueCurvature a b ((0:F),t)=(1-t)•extDeriv a 0+t•extDeriv b 0 at h
  have he : (1-t)+t=1 := sub_add_cancel _ _
  rw [←hSame,←add_smul,he,one_smul] at h
  rw [h]
  exact hN

#print axioms actual_contact_plaque_curvature_formula
#print axioms actual_contact_pfaff_domain_open
#print axioms actual_contact_pfaff_domain_center
end CannasHarness.Smooth.Ch10ActualNativePfaffPencil

