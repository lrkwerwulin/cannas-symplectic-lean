import CannasHarness.Chapter28ActualMarkedWholeGroupRelativePrimitive
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function MeasureTheory ContinuousAlternatingMap
open scoped Manifold ContDiff Interval
namespace RawActualMarkedWholeGroupRelativePrimitive
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualConvexRadialTwoFormData
open CannasHarness.Chapter28ActualRadialHomotopyProjectionJets
open CannasHarness.Chapter28ActualRadialHomotopyEquivarianceJets
open CannasHarness.Chapter28ActualNativeRadialPrimitiveIntegral
open CannasHarness.Chapter28ActualNativeRadialPrimitiveBasic
open CannasHarness.Chapter28ActualMarkedWholeGroupRelativePrimitive

abbrev P := ℝ×ℝ
local notation "Iₚ" => 𝓘(ℝ,P)
local notation "I𝕥" => (ModelWithCorners.prod 𝓘(ℝ,ℝ) Iₚ)
local notation "A₁" => (P [⋀^Fin 1]→L[ℝ]ℝ)

def actualPlaneRadial : ℝ×P→P := fun z↦z.1 • z.2

theorem actualPlaneRadial_smooth : ContMDiff I𝕥 Iₚ ∞ actualPlaneRadial :=
  contMDiff_fst.smul contMDiff_snd

theorem raw_actual_nonzero_time_and_space :
    actualRadialTimeVelocity (E:=P) actualPlaneRadial (1/2) (2,3)=(2,3) ∧
      actualRadialSpatialJet (E:=P) actualPlaneRadial (1/2) (2,3) (8,-6)=(4,-3) := by
  have h := actualRadialHomotopy_projectionJets (id:P→P) univ isOpen_univ contMDiff_id.contMDiffOn
    actualPlaneRadial univ isOpen_univ actualPlaneRadial_smooth.contMDiffOn
    (fun z _↦⟨mem_univ _,mem_univ _,rfl⟩) (1/2) (2,3) (mem_univ _)
  dsimp only at h
  rw [mfderiv_id,mfderiv_id] at h
  refine ⟨h.1,?_⟩
  refine (h.2 (8,-6)).trans ?_
  change ((1/2:ℝ)*8,(1/2:ℝ)*(-6))=(4,-3)
  norm_num

def dy : A₁ := ofSubsingletonLIE (0:Fin 1) (ContinuousLinearMap.snd ℝ ℝ ℝ)
def area : P [⋀^Fin 2]→L[ℝ]ℝ :=
  alternatizeUncurryFin ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight dy)
def areaForm : Form P P 2 := fun _↦area

theorem raw_actual_physical_integral_half :
    (∫s : ℝ in 0..1,actualNativeRadialPhysicalIntegrand actualPlaneRadial areaForm (1,0) (0,1) s)=(1:ℝ)/2 := by
  have hΔ (p:P) (_:p∈(Set.univ:Set P)) (u v:P) :
      let A : P→L[ℝ]P := mfderiv Iₚ Iₚ (id:P→P) p
      Form.eval₂ areaForm p u v=area ![A u,A v] := by
    dsimp only
    rw [mfderiv_id]
    rfl
  have h (s:ℝ) : actualNativeRadialPhysicalIntegrand actualPlaneRadial areaForm (1,0) (0,1) s=s := by
    have h' := actualRadialOriginalIntegrand_eq_transverse (id:P→P) univ isOpen_univ contMDiff_id.contMDiffOn
      actualPlaneRadial univ isOpen_univ actualPlaneRadial_smooth.contMDiffOn
      (fun z _↦⟨mem_univ _,mem_univ _,rfl⟩) (fun _↦area) areaForm hΔ s (1,0) (mem_univ _) (0,1)
    dsimp only at h'
    rw [mfderiv_id] at h'
    have hA : area ![((1,0):P),(0,1)]=1 := by
      rw [area,actualRadialAlternatize_one_eval]
      change (1:ℝ)*1-0*0=1
      norm_num
    change _=s * area ![((1,0):P),(0,1)] at h'
    rwa [hA,mul_one] at h'
  simp_rw [h]
  rw [integral_id]
  norm_num

#print axioms actualRadialHomotopy_projectionJets
#print axioms actualRadialHomotopy_equivariantJets
#print axioms actualRadialHomotopy_fundamental
#print axioms actualRadialPrimitive_eval_integral
#print axioms actualRadialOriginalIntegrand_eq_transverse
#print axioms actualRadialOriginalPrimitive_eq_physicalIntegral
#print axioms actualRadialPhysicalPrimitive_basic
#print axioms actualMixedOriginalTensor_eq_readout
#print axioms exists_actualMarkedWholeGroupRelativePrimitive
#print axioms raw_actual_nonzero_time_and_space
#print axioms raw_actual_physical_integral_half

end RawActualMarkedWholeGroupRelativePrimitive
