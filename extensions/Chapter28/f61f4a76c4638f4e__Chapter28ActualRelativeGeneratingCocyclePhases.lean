import CannasHarness.Chapter28ActualRelativeAdditiveCocycleCorrection
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.TangentCone.Real

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
open scoped ContDiff
namespace CannasHarness.Chapter28ActualRelativeGeneratingCocyclePhases
open CannasHarness.Chapter28ActualRelativeAdditiveCocycleCorrection
variable {E I K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actualMomentPatchWithinGradient_smooth
    (S U : Set E) (hS : UniqueDiffOn ℝ S) (hU : IsOpen U) (a : E→ℝ)
    (ha : ContDiffOn ℝ ∞ a (S∩U)) :
    ContDiffOn ℝ ∞ (fderivWithin ℝ a S) (S∩U) := by
  refine (ha.fderivWithin (hS.inter hU) (by simp : ∞+1≤(∞:ℕ∞ω))).congr ?_
  intro x hx
  exact (fderivWithin_inter (hU.mem_nhds hx.2)).symm

/-- The derivatives on the SAME relative moment base form the desired
coboundary; we do not replace derivatives by an arbitrary open
extension across the boundary. -/
theorem actualRelativeGeneratingCocycle_differential
    (S : Set E) (hS : UniqueDiffOn ℝ S) (U : I→Set E) (hU : ∀ i,IsOpen (U i))
    (a : I→E→ℝ) (c : I→I→E→ℝ) (ha : ∀ i,ContDiffOn ℝ ∞ (a i) (S∩U i))
    (hd : ∀ i j x, x∈(S∩U i)∩U j → a j x-a i x=c i j x)
    (i j : I) {x : E} (hx : x∈(S∩U i)∩U j) :
    fderivWithin ℝ (a j) S x-fderivWithin ℝ (a i) S x=fderivWithin ℝ (c i j) S x := by
  have hU0 : ∀ k, x∈U k→S∩U k∈𝓝[S] x := by
    intro k hk
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ((hU k).mem_nhds hk)] with y hy hky
    exact ⟨hy,hky⟩
  have hD (k:I) (hk:x∈U k) : DifferentiableWithinAt ℝ (a k) S x :=
    (((ha k) x ⟨hx.1.1,hk⟩).mono_of_mem_nhdsWithin (hU0 k hk)).differentiableWithinAt (by simp)
  have hh : (fun y => a j y-a i y) =ᶠ[𝓝[S] x] c i j := by
    filter_upwards [hU0 i hx.1.2,hU0 j hx.2] with y hy hj
    exact hd i j y ⟨hy,hj.2⟩
  rw [←fderivWithin_fun_sub (hS x hx.1.1) (hD j hx.2) (hD i hx.1.2)]
  exact hh.fderivWithin_eq_of_mem hx.1.1

/-- Actual period-one torus translation from the native relative
gradient of the scalar potential in the fixed ambient marking. -/
def actualRelativeGeneratingPhase
    (L : K→((E→L[ℝ]ℝ)→L[ℝ]ℝ)) (S : Set E) (a : E→ℝ) (x : E) : K→Circle :=
  fun k=>Circle.exp (2*Real.pi*L k (fderivWithin ℝ a S x))

theorem actualRelativeGeneratingPhase_continuousOn
    (L : K→((E→L[ℝ]ℝ)→L[ℝ]ℝ)) (S U : Set E) (hS : UniqueDiffOn ℝ S) (hU : IsOpen U)
    (a : E→ℝ) (ha : ContDiffOn ℝ ∞ a (S∩U)) :
    ContinuousOn (actualRelativeGeneratingPhase L S a) (S∩U) := by
  apply continuousOn_pi.mpr
  intro k
  exact Circle.exp.continuous.comp_continuousOn
    (continuousOn_const.mul ((L k).continuous.comp_continuousOn
      (actualMomentPatchWithinGradient_smooth S U hS hU a ha).continuousOn))

theorem actualRelativeGeneratingPhase_difference
    (L : K→((E→L[ℝ]ℝ)→L[ℝ]ℝ)) (S : Set E) (hS : UniqueDiffOn ℝ S)
    (U : I→Set E) (hU : ∀ i,IsOpen (U i))
    (a : I→E→ℝ) (c : I→I→E→ℝ) (ha : ∀ i,ContDiffOn ℝ ∞ (a i) (S∩U i))
    (hd : ∀ i j x, x∈(S∩U i)∩U j → a j x-a i x=c i j x)
    (i j : I) (x : E) (hx : x∈(S∩U i)∩U j) :
    actualRelativeGeneratingPhase L S (a j) x=
      actualRelativeGeneratingPhase L S (a i) x*actualRelativeGeneratingPhase L S (c i j) x := by
  have h := actualRelativeGeneratingCocycle_differential S hS U hU a c ha hd i j hx
  have h' : fderivWithin ℝ (a j) S x=fderivWithin ℝ (a i) S x+fderivWithin ℝ (c i j) S x := by
    calc
      _ = (fderivWithin ℝ (a j) S x-fderivWithin ℝ (a i) S x)+fderivWithin ℝ (a i) S x :=
        (sub_add_cancel _ _).symm
      _ = _ := by rw [h,add_comm]
  funext k
  change Circle.exp (2*Real.pi*L k (fderivWithin ℝ (a j) S x))=
    Circle.exp (2*Real.pi*L k (fderivWithin ℝ (a i) S x))*
    Circle.exp (2*Real.pi*L k (fderivWithin ℝ (c i j) S x))
  rw [h',map_add,mul_add,Circle.exp_add]

/-- The globally constructed relative scalar potentials give actual
period-one phase gauges with the correct multiplicative difference.
No arbitrary global lift of a circle cocycle is claimed. -/
theorem exists_actual_relative_generating_phase_coboundary [FiniteDimensional ℝ E] [Fintype I]
    (L : K→((E→L[ℝ]ℝ)→L[ℝ]ℝ)) (S : Set E) (hS : IsClosed S)
    (hConv : Convex ℝ S) (hInt : (interior S).Nonempty)
    (U : I→Set E) (hU : ∀i,IsOpen (U i)) (hCover : S⊆⋃ i,U i)
    (c : I→I→E→ℝ) (hc : ∀ i j,ContDiffOn ℝ ∞ (c i j) ((S∩U i)∩U j))
    (hC : ∀ k i j x,x∈S → x∈U k → x∈U i → x∈U j → c k i x+c i j x=c k j x) :
    ∃ a : I→E→ℝ,
      (∀i,ContDiffOn ℝ ∞ (a i) (S∩U i)) ∧
      (∀ i,ContinuousOn (actualRelativeGeneratingPhase L S (a i)) (S∩U i)) ∧
      (∀ i j x,x∈(S∩U i)∩U j→actualRelativeGeneratingPhase L S (a j) x=
        actualRelativeGeneratingPhase L S (a i) x*actualRelativeGeneratingPhase L S (c i j) x) := by
  obtain ⟨a,ha,hd⟩ := exists_actual_relative_additive_coboundary S hS U hU hCover c hc hC
  have hDiff := uniqueDiffOn_convex hConv hInt
  exact ⟨a,ha,fun i=>actualRelativeGeneratingPhase_continuousOn L S (U i) hDiff (hU i) (a i) (ha i),
    actualRelativeGeneratingPhase_difference L S hDiff U hU a c ha hd⟩

end CannasHarness.Chapter28ActualRelativeGeneratingCocyclePhases
