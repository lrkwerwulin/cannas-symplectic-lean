import CannasHarness.Chapter22ActualSO3GramAtlas
import CannasHarness.Chapter22ActualSO3CotangentJoint
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Algebra.SMul

/-! Cannas da Silva §22.4 b009. Global joint smoothness of the actual
original SO(3) cotangent lift on its actual native Gram manifold.
The original identity-window proof is recentered at every rotation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Chapter22ActualSO3CotangentGlobal

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentJoint

abbrev Rotation := Chapter22ActualSO3GramIdentityChart.SO3
local notation "IR" => (𝓘(ℝ,Skew))
local notation "IT" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

/-- Literal joint map of the original group on the true Hom total space. -/
def originalCotangentRotation (p : Rotation × NativeCotangent) : NativeCotangent :=
  nativeCotangentRotation p.1 p.2

def originalCotangentRotationWindow (g : Rotation) : Set (Rotation × NativeCotangent) :=
  (chartAt Skew g).source ×ˢ univ

theorem originalCotangentRotationWindow_isOpen (g : Rotation) :
    IsOpen (originalCotangentRotationWindow g) :=
  (chartAt Skew g).open_source.prod isOpen_univ

theorem originalCotangentRotationWindow_mem (p : Rotation × NativeCotangent) :
    p ∈ originalCotangentRotationWindow p.1 :=
  ⟨mem_chart_source Skew p.1,mem_univ p.2⟩

/-- The center is a genuine rotation, and the translated chart has
no surrogate group element or extra local lift assumption. -/
theorem originalCotangentRotation_recenter (g : Rotation) (p : Rotation × NativeCotangent)
    (hp : p ∈ originalCotangentRotationWindow g) :
    originalCotangentRotation p =
      nativeCotangentRotation g (gramJointRotation (chartAt Skew g p.1,p.2)) := by
  have hmem : p.1 ∈ (chartAt Skew g).source := hp.1
  rw [actualSO3Gram_chartAt,translatedGramChart_source] at hmem
  have hrec : actualSO3IdentityGramChart.symm (chartAt Skew g p.1) = g⁻¹ * p.1 := by
    rw [actualSO3Gram_chartAt,translatedGramChart_apply]
    exact actualSO3IdentityGramChart.left_inv hmem
  unfold originalCotangentRotation gramJointRotation
  rw [hrec,← nativeCotangentRotation_mul,← mul_assoc,mul_inv_cancel,one_mul]

/-- Joint smoothness on a whole actual group-chart source times every
point of the original cotangent bundle. -/
theorem originalCotangentRotation_smoothOn_window (g : Rotation) :
    ContMDiffOn (ModelWithCorners.prod IR IT) IT ∞ originalCotangentRotation
      (originalCotangentRotationWindow g) := by
  have hg : ContMDiffOn IR IR ∞ (chartAt Skew g) (chartAt Skew g).source :=
    contMDiffOn_chart
  have hi : ContMDiff IT IT ∞ (@id NativeCotangent) := contMDiff_id
  have hc : ContMDiffOn (ModelWithCorners.prod IR IT) (ModelWithCorners.prod IR IT) ∞
      (Prod.map (chartAt Skew g) (@id NativeCotangent)) (originalCotangentRotationWindow g) :=
    hg.prodMap hi.contMDiffOn
  have hmaps : MapsTo (Prod.map (chartAt Skew g) (@id NativeCotangent))
      (originalCotangentRotationWindow g) gramJointWindow := by
    intro p hp
    have hmember := (chartAt Skew g).map_source hp.1
    rw [actualSO3Gram_chartAt,translatedGramChart_target] at hmember
    exact ⟨hmember,mem_univ _⟩
  have hr := (nativeCotangentRotation_smooth g).comp_contMDiffOn
    (gramJointRotation_smooth.comp hc hmaps)
  exact hr.congr (fun p hp ↦ originalCotangentRotation_recenter g p hp)

/-- This is C∞ on the *whole* product of actual manifolds, not only
the identity component of a chart and not just separate smoothness. -/
theorem originalCotangentRotation_global_smooth :
    ContMDiff (ModelWithCorners.prod IR IT) IT ∞ originalCotangentRotation := by
  apply contMDiff_of_locally_contMDiffOn
  intro p
  exact ⟨originalCotangentRotationWindow p.1,originalCotangentRotationWindow_isOpen p.1,
    originalCotangentRotationWindow_mem p,originalCotangentRotation_smoothOn_window p.1⟩

/-- Reuse the literal previously verified action laws, without choosing
an alternative action on the same type. -/
@[reducible] def actualSO3CotangentMulAction : MulAction Rotation NativeCotangent where
  smul := nativeCotangentRotation
  one_smul := nativeCotangentRotation_one
  mul_smul := nativeCotangentRotation_mul

attribute [local instance] actualSO3CotangentMulAction

/-- The original now globally smooth action packaged in Mathlib's native
class for the very same Gram model and actual Hom bundle. -/
theorem actualSO3Cotangent_contMDiffSMul :
    ContMDiffSMul IR IT ∞ Rotation NativeCotangent :=
  ⟨originalCotangentRotation_global_smooth⟩

#print axioms originalCotangentRotationWindow_isOpen
#print axioms originalCotangentRotation_recenter
#print axioms originalCotangentRotation_smoothOn_window
#print axioms originalCotangentRotation_global_smooth
#print axioms actualSO3CotangentMulAction
#print axioms actualSO3Cotangent_contMDiffSMul
end CannasHarness.Chapter22ActualSO3CotangentGlobal
