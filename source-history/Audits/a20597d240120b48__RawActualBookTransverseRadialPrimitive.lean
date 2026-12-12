import CannasHarness.Chapter28ActualBookTransverseRadialPrimitive
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set MeasureTheory ContinuousAlternatingMap
open scoped ContDiff Interval
namespace RawActualBookTransverseRadialPrimitive
open CannasHarness.Chapter28ActualConvexRadialTwoFormData
open CannasHarness.Chapter28ActualOpenRadialPrimitive
open CannasHarness.Chapter28ActualBookTransverseRadialPrimitive

abbrev P := ℝ×ℝ
local notation "A₁" => (P [⋀^Fin 1]→L[ℝ]ℝ)
local notation "A₂" => (P [⋀^Fin 2]→L[ℝ]ℝ)

def dy : A₁ := ofSubsingletonLIE (0:Fin 1) (ContinuousLinearMap.snd ℝ ℝ ℝ)
def area : A₂ := alternatizeUncurryFin ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight dy)

theorem area_apply (u v:P) : area ![u,v]=u.1*v.2-v.1*u.2 := by
  unfold area
  rw [actualRadialAlternatize_one_eval]
  rfl

def changingArea (p:P) : A₂ := p.1 • area
def literalPrimitive := actualConvexRadialOneForm changingArea 0

theorem changingArea_smooth : ContDiff ℝ ∞ changingArea :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.smul contDiff_const

theorem changingArea_closed (p:P) : extDeriv changingArea p=0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  change (extDeriv changingArea p).toAlternatingMap v=0
  apply AlternatingMap.map_linearDependent
  intro hv
  have h := hv.fintype_card_le_finrank
  norm_num [Module.finrank_prod] at h

theorem raw_exact_and_full_zero_jet :
    HasFDerivAt literalPrimitive (0:P→L[ℝ]A₁) 0 ∧
      extDeriv literalPrimitive (1,0) ![(1,0),(0,1)]=1 := by
  have h := actualOpenRadialPrimitive_onConvexNeighborhood (Set.univ:P→Prop) Set.univ
    isOpen_univ isClosed_univ convex_univ Subset.rfl changingArea changingArea_smooth.contDiffOn
    (fun p _↦changingArea_closed p) 0 (by simp) (by simp [changingArea])
  refine ⟨h.2.2.1,?_⟩
  change extDeriv (actualConvexRadialOneForm changingArea 0) (1,0) ![(1,0),(0,1)]=1
  rw [h.2.2.2 (1,0) (by simp)]
  simp [changingArea,area_apply]

theorem raw_actual_radial_integral_one_third :
    literalPrimitive (1,0) ![(0,1)]=(1:ℝ)/3 := by
  let F := fun t:ℝ↦actualConvexRadialTwoFormIntegrand changingArea 0 ((1,0),t)
  let I := Icc (0:ℝ) 1
  let ev := actualRadialAltEval ![((0,1):P)]
  have hf : ContDiffOn ℝ ∞ (actualConvexRadialTwoFormIntegrand changingArea 0) ((Set.univ:Set P)×ˢI) :=
    actualConvexRadialTwoFormIntegrand_smooth Set.univ convex_univ changingArea changingArea_smooth.contDiffOn 0
      (mem_univ _)
  have hC : ContinuousOn F I := hf.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ ht↦⟨mem_univ _,ht⟩)
  have hi := hC.intervalIntegrable_of_Icc (μ:=volume) zero_le_one
  change ev (∫t : ℝ in 0..1,F t)=(1:ℝ)/3
  rw [←ev.intervalIntegral_comp_comm hi]
  have heq (t:ℝ) : ev (F t)=t^2 := by
    change t*changingArea (actualConvexRadialPoint 0 (((1,0):P),t)) ![((1,0):P)-0,(0,1)]=t^2
    simp [actualConvexRadialPoint,changingArea,area_apply,smul_eq_mul,pow_two]
  simp_rw [heq]
  rw [integral_pow]
  norm_num

#print axioms actualConvexRadialOneForm_center
#print axioms actualConvexRadialOneForm_hasFDerivAt_center_zero
#print axioms actualOpenRadialPrimitive_onConvexNeighborhood
#print axioms exists_actualOpenRadialPrimitive
#print axioms exists_actualBookTransverseRadialPrimitive
#print axioms raw_exact_and_full_zero_jet
#print axioms raw_actual_radial_integral_one_third

end RawActualBookTransverseRadialPrimitive
