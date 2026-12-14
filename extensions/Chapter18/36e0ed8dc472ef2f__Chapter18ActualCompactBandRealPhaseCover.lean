import CannasHarness.Chapter18NativePeriodStandardTorusCover

/-! The true normalized real phase cover has the same base order
as the actual Hamiltonian endpoint. The standard circle target,
actual exponential, full integer relation and native local branches
are the independently verified original finite product cover. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18JointRegular

open Ch18NativePeriodLattice CannasHarness.Chapter29StandardCircleProductManifold
variable {n : ℕ}
local notation "Y" => (Fin n→ℝ)
local notation "IYY" => 𝓘(ℝ,(Fin n→ℝ) × (Fin n→ℝ))
local notation "T" => (NativePeriodTorusProduct n n)
local notation "IT" => (nativePeriodTorusModel n n)

def actualStandardPeriodPhaseCover (z : Y×Y) : T :=
  nativePeriodTorusParameter (k := n) (l := n) z.swap

theorem actualStandardPeriodPhaseCover_fst (z : Y×Y) :
    (actualStandardPeriodPhaseCover z).1=z.1 := rfl

theorem actualStandardPeriodPhaseCover_fibers (x y : Y×Y) :
    actualStandardPeriodPhaseCover x=actualStandardPeriodPhaseCover y ↔
       x.1=y.1 ∧ ∃ k : IntPeriodBlock n, x.2-y.2=castBlock k := by
  change nativePeriodTorusParameter x.swap=nativePeriodTorusParameter y.swap ↔ _
  rw [nativePeriodTorusParameter_fibres]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨sub_eq_zero.mp (congrArg Prod.snd hk),k,congrArg Prod.fst hk⟩
  · rintro ⟨h,k,hk⟩
    exact ⟨k,Prod.ext hk (sub_eq_zero.mpr h)⟩

theorem actualStandardPeriodPhaseCover_contMDiff :
    letI := standardCircleProductChartedSpace (Fin n)
    ContMDiff IYY IT ∞ (actualStandardPeriodPhaseCover (n := n)) := by
  letI := standardCircleProductChartedSpace (Fin n)
  let S : (Y×Y) ≃L[ℝ] (Y×Y) := ContinuousLinearEquiv.prodComm ℝ Y Y
  have hS : ContMDiff IYY IYY ∞ (Prod.swap : Y×Y→Y×Y) := S.contDiff.contMDiff
  exact nativePeriodTorusParameter_contMDiff.comp hS

theorem actualStandardPeriodPhaseCover_smooth_rightInverseAt (z : T) :
    letI := standardCircleProductChartedSpace (Fin n)
    ∃ a : T→(Y×Y), ContMDiffAt IT IYY ∞ a z ∧
      RightInverse a actualStandardPeriodPhaseCover := by
  letI := standardCircleProductChartedSpace (Fin n)
  obtain ⟨s,hs,hI⟩ := nativePeriodTorusParameter_smooth_rightInverseAt z
  let S : (Y×Y) ≃L[ℝ] (Y×Y) := ContinuousLinearEquiv.prodComm ℝ Y Y
  have hS : ContMDiff IYY IYY ∞ (Prod.swap : Y×Y→Y×Y) := S.contDiff.contMDiff
  refine ⟨Prod.swap ∘ s,hS.contMDiffAt.comp z hs,?_⟩
  intro w
  change nativePeriodTorusParameter (s w).swap.swap = w
  rw [Prod.swap_swap]
  exact hI w

theorem actualStandardPeriodPhaseCover_surjective : Surjective (actualStandardPeriodPhaseCover (n := n)) := by
  intro z
  obtain ⟨a,_,h⟩ := actualStandardPeriodPhaseCover_smooth_rightInverseAt z
  exact ⟨a z,h z⟩

#print axioms actualStandardPeriodPhaseCover_fibers
#print axioms actualStandardPeriodPhaseCover_smooth_rightInverseAt
end CannasHarness.Smooth.Ch18JointRegular
