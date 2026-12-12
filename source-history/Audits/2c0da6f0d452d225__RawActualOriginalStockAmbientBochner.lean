import CannasHarness.Chapter28ActualOriginalStockAmbientBochner

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.RawActualOriginalStockAmbientBochner
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalStockAmbientLinearization
open CannasHarness.Chapter28ActualOriginalStockAmbientBochner

local notation "T" => (Unit→Circle)
local notation "D" => CircleProductModel Unit
local notation "Iᵀ" => 𝓘(ℝ,D)
local notation "Iᶜ" => 𝓘(ℝ,ℂ)
local instance rawAtlas : ChartedSpace D T := standardCircleProductChartedSpace Unit

/-- The literal multiplication action on the complex plane, as
an original stock-manifold input without any supplied chart. -/
def rawRotation : SmoothAction D T ℂ ℂ where
  action g z := (g ():ℂ)*z
  one z := by simp
  mul g h z := by
    change ((g ()*h ():Circle):ℂ)*z=(g ():ℂ)*((h ():ℂ)*z)
    rw [Circle.coe_mul,mul_assoc]
  smooth := by
    letI := finrank_real_complex_fact'
    have hPhase : ContMDiff Iᵀ Iᶜ ∞ (fun g:T↦(g ():ℂ)) :=
      (contMDiff_coe_sphere (E:=ℂ) (n:=1)).comp (standardCircleProduct_eval_contMDiff Unit ())
    have hMul : ContMDiff ((Iᶜ).prod Iᶜ) Iᶜ ∞ (fun q : (Complex × Complex) ↦ q.1*q.2) := by
      rw [←modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact (contDiff_fst.mul contDiff_snd).contMDiff
    exact hMul.comp ((hPhase.comp contMDiff_fst).prodMk contMDiff_snd)

theorem rawRotation_fixes_origin (g:T) : rawRotation.action g 0=0 := mul_zero _

/-- Native derivative representation really is multiplication by the
given nontrivial phase, not a separate abstract intertwiner. -/
theorem rawRotation_native_derivative (g:T) (v:ℂ) :
    actualStockOriginalTangentEquiv rawRotation 0 rawRotation_fixes_origin g v=(g ():ℂ)*v := by
  have hL : HasFDerivAt (rawRotation.action g) ((ContinuousLinearMap.mul ℝ ℂ) (g ():ℂ)) (0:ℂ) :=
    ((ContinuousLinearMap.mul ℝ ℂ) (g ():ℂ)).hasFDerivAt
  rw [actualStockOriginalTangentEquiv_apply]
  change (mfderiv Iᶜ Iᶜ (rawRotation.action g) 0) v=_
  rw [hL.hasMFDerivAt.mfderiv]
  rfl

/-- Over the original complex plane, the output is invertible on
genuine open subsets and the nontrivial rotation agrees with each
of the native directions. -/
theorem raw_actual_rotation_chart :
    ∃ C:PartialDiffeomorph Iᶜ Iᶜ ℂ ℂ ∞,(0:ℂ)∈C.source ∧ C 0=0 ∧
      HasMFDerivAt Iᶜ Iᶜ C 0 (ContinuousLinearMap.id ℝ ℂ) ∧
      ∀ q∈C.source,∀g:T,rawRotation.action g q∈C.source ∧
        C (rawRotation.action g q)=(g ():ℂ)*(C q) ∧
        C.symm ((g ():ℂ)*(C q))=rawRotation.action g q := by
  obtain ⟨C,h0,hC,hD,h⟩ :=
    exists_actualOriginalStockAmbientBochnerChart rawRotation (0:ℂ) rawRotation_fixes_origin
  refine ⟨C,h0,hC,hD,?_⟩
  intro q hq g
  obtain ⟨hg,hEq⟩ := h q hq g
  rw [rawRotation_native_derivative] at hEq
  refine ⟨hg,hEq,?_⟩
  rw [←hEq]
  exact C.left_inv hg

#print axioms rawRotation_native_derivative
#print axioms raw_actual_rotation_chart
end CannasHarness.RawActualOriginalStockAmbientBochner
