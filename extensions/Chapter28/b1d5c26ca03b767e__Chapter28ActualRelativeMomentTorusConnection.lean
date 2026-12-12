import CannasHarness.Chapter28ActualNativeRelativePhaseLogarithmicDerivative
import CannasHarness.Chapter28ActualRelativeAdditiveCocycleCorrection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
open scoped ContDiff
namespace CannasHarness.Chapter28ActualRelativeMomentTorusConnection
open CannasHarness.Chapter28ActualNativeRelativePhaseLogarithmicDerivative
open CannasHarness.Chapter28ActualFiniteMomentPatchWeights
open CannasHarness.Chapter28ActualRelativeAdditiveCocycleCorrection
variable {E I K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exact normalized coordinate logarithmic differentials of the
actual circle-transition family, never using a global real branch. -/
def actualPhaseTransitionDifferential (S : Set E) (g : I→I→E→K→Circle)
    (l : K) (i j : I) (x : E) : E→L[ℝ]ℝ :=
  actualNativePhaseLogWithin S (fun y=>g i j y l) x

theorem actualPhaseTransitionDifferential_smooth
    (S : Set E) (hS : UniqueDiffOn ℝ S) (U : I→Set E) (hU : ∀i,IsOpen (U i))
    (g : I→I→E→K→Circle)
    (hg : ∀ i j l,ContDiffOn ℝ ∞ (fun x=>(g i j x l:ℂ)) ((S∩U i)∩U j))
    (l : K) (i j : I) :
    ContDiffOn ℝ ∞ (actualPhaseTransitionDifferential S g l i j) ((S∩U i)∩U j) := by
  rw [inter_assoc]
  apply actualNativePhaseLogWithin_smooth S (U i∩U j) hS ((hU i).inter (hU j))
  rw [←inter_assoc]
  exact hg i j l

/-- A genuine multiplicative phase cocycle yields an additive
fderivWithin logarithmic differential cocycle. This is stronger than a
claim requiring independently supplied real angle lifts to agree. -/
theorem actualPhaseTransitionDifferential_cocycle
    (S : Set E) (hS : UniqueDiffOn ℝ S) (U : I→Set E) (hU : ∀i,IsOpen (U i))
    (g : I→I→E→K→Circle)
    (hg : ∀ i j l,ContDiffOn ℝ ∞ (fun x=>(g i j x l:ℂ)) ((S∩U i)∩U j))
    (hG : ∀ k i j x,x∈S → x∈U k → x∈U i → x∈U j → g k i x*g i j x=g k j x)
    (l : K) (k i j : I) (x : E) (hx : x∈S) (hk : x∈U k) (hi : x∈U i) (hj : x∈U j) :
    actualPhaseTransitionDifferential S g l k i x+actualPhaseTransitionDifferential S g l i j x=
      actualPhaseTransitionDifferential S g l k j x := by
  have hN (a:I) (ha:x∈U a) : U a∈𝓝[S] x := mem_nhdsWithin_of_mem_nhds ((hU a).mem_nhds ha)
  have hD (a b:I) (ha:x∈U a) (hb:x∈U b) :
      DifferentiableWithinAt ℝ (fun y=>(g a b y l:ℂ)) S x := by
    have hRel : ((S∩U a)∩U b)∈𝓝[S] x := by
      filter_upwards [self_mem_nhdsWithin,hN a ha,hN b hb] with y hy hya hyb
      exact ⟨⟨hy,hya⟩,hyb⟩
    exact ((hg a b l x ⟨⟨hx,ha⟩,hb⟩).mono_of_mem_nhdsWithin hRel).differentiableWithinAt
      (by simp)
  have hgerm : (fun y=>g k i y l*g i j y l)=ᶠ[𝓝[S] x](fun y=>g k j y l) := by
    filter_upwards [self_mem_nhdsWithin,hN k hk,hN i hi,hN j hj] with y hy hyk hyi hyj
    exact congrFun (hG k i j y hy hyk hyi hyj) l
  exact (actualNativePhaseLogWithin_mul S _ _ x (hS x hx) (hD k i hk hi) (hD i j hi hj)).symm.trans
    (actualNativePhaseLogWithin_congr hx hgerm)

variable [Fintype I]

/-- Actual relative connection forms in the same original local
phase markings; one genuine smooth subordinate partition constructs
all coordinate forms simultaneously. -/
def actualMomentPhaseConnectionForms {S : Set E} {U : I→Set E}
    (ρ : ActualFiniteMomentPatchWeights S U) (g : I→I→E→K→Circle)
    (l : K) (i : I) : E→(E→L[ℝ]ℝ) :=
  actualRelativePatchCorrection ρ (actualPhaseTransitionDifferential S g l) i

theorem exists_actual_moment_phase_connection_forms [FiniteDimensional ℝ E]
    (S : Set E) (hS : IsClosed S) (hConv : Convex ℝ S) (hInt : (interior S).Nonempty)
    (U : I→Set E) (hU : ∀i,IsOpen (U i)) (hCover : S⊆⋃ i,U i)
    (g : I→I→E→K→Circle)
    (hg : ∀ i j l,ContDiffOn ℝ ∞ (fun x=>(g i j x l:ℂ)) ((S∩U i)∩U j))
    (hG : ∀ k i j x,x∈S → x∈U k → x∈U i → x∈U j → g k i x*g i j x=g k j x) :
    ∃ ρ : ActualFiniteMomentPatchWeights S U,
      (∀ l i,ContDiffOn ℝ ∞ (actualMomentPhaseConnectionForms ρ g l i) (S∩U i)) ∧
      (∀ l i j x,x∈(S∩U i)∩U j → actualMomentPhaseConnectionForms ρ g l j x-
        actualMomentPhaseConnectionForms ρ g l i x=actualPhaseTransitionDifferential S g l i j x) := by
  obtain ⟨ρ⟩ := exists_actual_finite_moment_patch_weights S hS U hU hCover
  have hDiff := uniqueDiffOn_convex hConv hInt
  refine ⟨ρ,?_,?_⟩
  · intro l i
    exact actualRelativePatchCorrection_smooth ρ hU (actualPhaseTransitionDifferential S g l)
      (actualPhaseTransitionDifferential_smooth S hDiff U hU g hg l) i
  · intro l i j x hx
    exact actualRelativePatchCorrection_difference ρ (actualPhaseTransitionDifferential S g l)
      (actualPhaseTransitionDifferential_cocycle S hDiff U hU g hg hG l) i j x hx

end CannasHarness.Chapter28ActualRelativeMomentTorusConnection
