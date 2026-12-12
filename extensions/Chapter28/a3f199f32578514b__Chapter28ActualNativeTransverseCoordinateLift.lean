import CannasHarness.Chapter28ActualOriginalStockMomentCoordinates

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 5200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualNativeTransverseCoordinateLift

variable {L D V V':Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [TopologicalSpace L] [ChartedSpace D L]
local notation "Iₗ" => 𝓘(ℝ,D)
local notation "I𝒱" => 𝓘(ℝ,V)
local notation "I𝒱'" => 𝓘(ℝ,V')
local notation "Iₓ" => 𝓘(ℝ,D×V)
local notation "Iₓ'" => 𝓘(ℝ,D×V')
local instance sourceStockProduct : ChartedSpace (D×V) (L×V) := prodChartedSpace D L V V
local instance targetStockProduct : ChartedSpace (D×V') (L×V') := prodChartedSpace D L V' V'

/-- The actual identity product of the computed native open partial
coordinate change, keeping every true angular variable. -/
def actualNativeTransverseCoordinateLift
    (e:PartialDiffeomorph I𝒱 I𝒱' V V' ∞) :
    PartialDiffeomorph Iₓ Iₓ' (L×V) (L×V') ∞ where
  toPartialEquiv := (PartialEquiv.refl L).prod e.toPartialEquiv
  open_source := isOpen_univ.prod e.open_source
  open_target := isOpen_univ.prod e.open_target
  contMDiffOn_toFun := by
    change ContMDiffOn Iₓ Iₓ' ∞ (fun q:L×V↦(q.1,e q.2)) (univ×ˢe.source)
    rw [modelWithCornersSelf_prod (E:=D) (F:=V),modelWithCornersSelf_prod (E:=D) (F:=V')]
    exact contMDiffOn_fst.prodMk (e.contMDiffOn_toFun.comp contMDiffOn_snd (fun _ hx↦hx.2))
  contMDiffOn_invFun := by
    change ContMDiffOn Iₓ' Iₓ ∞ (fun q:L×V'↦(q.1,e.symm q.2)) (univ×ˢe.target)
    rw [modelWithCornersSelf_prod (E:=D) (F:=V'),modelWithCornersSelf_prod (E:=D) (F:=V)]
    exact contMDiffOn_fst.prodMk (e.contMDiffOn_invFun.comp contMDiffOn_snd (fun _ hx↦hx.2))

@[simp] theorem actualNativeTransverseCoordinateLift_apply
    (e:PartialDiffeomorph I𝒱 I𝒱' V V' ∞) (q:L×V) :
    actualNativeTransverseCoordinateLift (L:=L) (D:=D) e q=(q.1,e q.2) := rfl

@[simp] theorem actualNativeTransverseCoordinateLift_source
    (e:PartialDiffeomorph I𝒱 I𝒱' V V' ∞) :
    (actualNativeTransverseCoordinateLift (L:=L) (D:=D) e).source=(univ:Set L)×ˢe.source := rfl

/-- True native differential of the inclusion of a fixed original
angular section. The model corners are the same self-products. -/
theorem actualNativeTransverseFixedAngle_hasMFDerivAt (t:L) (x:V) :
    HasMFDerivAt I𝒱 Iₓ (fun y:V↦(t,y)) x (ContinuousLinearMap.inr ℝ D V) := by
  have hf : HasMFDerivAt I𝒱 Iₗ (fun _ : V↦t) x (0:V→L[ℝ]D) := hasMFDerivAt_const _ _
  have hs : HasMFDerivAt I𝒱 I𝒱 (fun y:V↦y) x (ContinuousLinearMap.id ℝ V) :=
    (hasFDerivAt_id x).hasMFDerivAt
  rw [modelWithCornersSelf_prod]
  exact hf.prodMk hs

#print axioms actualNativeTransverseCoordinateLift_apply
#print axioms actualNativeTransverseFixedAngle_hasMFDerivAt
end CannasHarness.Chapter28ActualNativeTransverseCoordinateLift
