import CannasHarness.Chapter28ActualOriginalMarkedSliceFaithful
import CannasHarness.Chapter29StandardCircleProductManifold

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
open Function Set Topology
open scoped ContDiff Manifold
namespace CannasHarness.RawMarkedOriginalSliceFaithfulness
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOriginalCompactElementFixedInterior
open CannasHarness.Chapter28ActualOriginalMarkedSliceFaithful
open CannasHarness.Chapter29StandardCircleProductManifold

local instance rawNativeStockChart : ChartedSpace (CircleProductModel Unit) (Unit→Circle) :=
  standardCircleProductChartedSpace Unit
local instance rawNativeStockLie : LieGroup 𝓘(ℝ,CircleProductModel Unit) ∞ (Unit→Circle) :=
  standardCircleProductLieGroup Unit

/-- The literal stock circle, rotating the actual native complex plane. -/
def rawOriginalRotation : SmoothAction (CircleProductModel Unit) (Unit→Circle) ℂ ℂ where
  action g z := (g ():ℂ)*z
  one z := by simp
  mul g h z := by simp [mul_assoc]
  smooth := by
    have he : ContMDiff 𝓘(ℝ,CircleProductModel Unit) 𝓘(ℝ,ℂ) ∞
        (fun g : Unit→Circle↦(g ():ℂ)) :=
      (ContinuousLinearMap.proj () : (Unit→ℂ)→L[ℝ]ℂ).contMDiff.comp
        (standardCircleProduct_complex_coe_contMDiff Unit)
    have hm : ContDiff ℝ ∞ (fun z : ℂ × ℂ ↦ z.1*z.2) := contDiff_fst.mul contDiff_snd
    exact hm.contMDiff.comp ((he.comp contMDiff_fst).prodMk_space contMDiff_snd)

theorem rawOriginalRotation_effective (g : Unit→Circle)
    (h : ∀ z : ℂ,rawOriginalRotation.action g z=z) : g=1 := by
  funext i
  cases i
  apply Subtype.ext
  change (g ():ℂ)=1
  have h₁ := h 1
  change (g ():ℂ)*1=1 at h₁
  simpa only [mul_one] using h₁

/-- A native identity jet at the original fixed origin reads out
the actual circle element, not a supplied linear model. -/
theorem rawOriginalRotation_actual_jet_detects_phase (g : Unit→Circle)
    (h : (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (rawOriginalRotation.action g) 0 : ℂ→L[ℝ]ℂ)=
      ContinuousLinearMap.id ℝ ℂ) : g=1 :=
  rawOriginalRotation_effective g
    (actualOriginalCompactElement_nativeJet_global rawOriginalRotation g 0 (by simp [rawOriginalRotation]) h)

theorem rawOriginal_actual_halfTurn_jet_not_identity :
    let g : Unit→Circle := fun _↦Circle.exp Real.pi
    (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (rawOriginalRotation.action g) 0 : ℂ→L[ℝ]ℂ)≠
      ContinuousLinearMap.id ℝ ℂ := by
  intro g h
  have he := rawOriginalRotation_actual_jet_detects_phase g h
  have hh : (Circle.exp Real.pi:ℂ)=1 := congrArg (fun f : Unit→Circle↦(f ():ℂ)) he
  rw [Circle.coe_exp,Complex.exp_pi_mul_I] at hh
  norm_num at hh

/-- Same actual finite product coordinates; the restriction
constructed inside the theorem is not assumed a separate action. -/
theorem rawOriginalRotation_actual_subgroup_action (g : Unit→Circle) (z : ℂ) :
    (actualMarkedSubgroupAction rawOriginalRotation (MonoidHom.id (Unit→Circle))
      contMDiff_id).action g z=(g ():ℂ)*z := rfl

end CannasHarness.RawMarkedOriginalSliceFaithfulness

#print axioms CannasHarness.Chapter28ActualOriginalCompactElementFixedInterior.actualOriginalElementFixedSet
#print axioms CannasHarness.Chapter28ActualOriginalCompactElementFixedInterior.actualOriginalElementFixedSet_closed
#print axioms CannasHarness.Chapter28ActualOriginalCompactElementFixedInterior.actualOriginalCompactElement_fixedInterior_clopen
#print axioms CannasHarness.Chapter28ActualOriginalCompactElementFixedInterior.actualOriginalCompactElement_nativeJet_fixedInterior
#print axioms CannasHarness.Chapter28ActualOriginalCompactElementFixedInterior.actualOriginalCompactElement_nativeJet_global
#print axioms CannasHarness.Chapter28ActualOriginalMarkedSliceFaithful.actualMarkedSubgroupAction
#print axioms CannasHarness.Chapter28ActualOriginalMarkedSliceFaithful.actualMarkedSubgroupAction_apply
#print axioms CannasHarness.Chapter28ActualOriginalMarkedSliceFaithful.actualOriginalMarkedSlice_faithful_of_fixed_summands
#print axioms CannasHarness.Chapter28ActualOriginalMarkedSliceFaithful.actualOriginalMarkedOrbitSlice_faithful
#print axioms CannasHarness.RawMarkedOriginalSliceFaithfulness.rawOriginalRotation
#print axioms CannasHarness.RawMarkedOriginalSliceFaithfulness.rawOriginalRotation_effective
#print axioms CannasHarness.RawMarkedOriginalSliceFaithfulness.rawOriginalRotation_actual_jet_detects_phase
#print axioms CannasHarness.RawMarkedOriginalSliceFaithfulness.rawOriginal_actual_halfTurn_jet_not_identity
#print axioms CannasHarness.RawMarkedOriginalSliceFaithfulness.rawOriginalRotation_actual_subgroup_action
