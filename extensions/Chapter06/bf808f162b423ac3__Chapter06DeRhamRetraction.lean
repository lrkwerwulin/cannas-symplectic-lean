import CannasHarness.Chapter06DeRhamFunctor
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06DeRhamRetraction
open Ch06DeRhamPullback Ch06DeRhamFunctor Ch06RelativeHomotopy Ch06RelativePoincareComplete
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
variable {k : ℕ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem retracts_on_submanifold (S : ClosedSubmanifold F N E M) {U : Set M}
    (hSU : range S.inclusion⊆U) (C : OpenTimeContraction S U) (q : N) :
    C.retraction (S.inclusion q)=q := by
  apply S.closedEmbedding.2.1
  exact (C.at_zero _ (hSU (mem_range_self q))).symm.trans (C.fixes q 0)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem inclusion_retraction_pullback (S : ClosedSubmanifold F N E M) {U : Set M}
    (hU : IsOpen U) (hSU : range S.inclusion⊆U) (C : OpenTimeContraction S U)
    (A : Form F N k) :
    Form.pullback (E := F) (F := E) S.inclusion
      (Form.pullback (E := E) (F := F) C.retraction A)=A := by
  have hS : ContMDiff IF IE ∞ S.inclusion := S.closedEmbedding.1.1
  have hEq : C.retraction ∘ S.inclusion=(id : N → N) :=
    funext (retracts_on_submanifold S hSU C)
  funext q
  have hrAt := (C.retraction_smooth _ (hSU (mem_range_self q))).contMDiffAt
    (hU.mem_nhds (hSU (mem_range_self q)))
  have hd := mfderiv_comp q (hrAt.mdifferentiableAt (by simp)) (hS.mdifferentiableAt (by simp))
  rw [hEq,mfderiv_id] at hd
  apply ContinuousAlternatingMap.ext
  intro vs
  change A (C.retraction (S.inclusion q))
    (fun i => (show E →L[ℝ] F from mfderiv IE IF C.retraction (S.inclusion q))
      ((show F →L[ℝ] E from mfderiv IF IE S.inclusion q) (vs i)))=A q vs
  rw [retracts_on_submanifold S hSU C q]
  exact congrArg (A q) (congrArg (fun L : F →L[ℝ] F => fun i => L (vs i)) hd).symm

/-- The true homotopy difference is a boundary in EVERY positive degree,
using native6.8 and actual inclusion/retraction pullbacks, not an abstract
quotient-space comparison. -/
theorem homotopy_difference_boundary (S : ClosedSubmanifold F N E M) {U : Set M}
    (hR : SmoothlyRetractsTo S U) (C : OpenTimeContraction S U)
    (A : Form E M (k+1)) (hA : A∈deRhamCocycles E M U (k+1)) :
    A-Form.pullback (E := E) (F := F) C.retraction
      (Form.pullback (E := F) (F := E) S.inclusion A)∈deRhamBoundaries E M U (k+1) := by
  let B := Form.pullback (E := F) (F := E) S.inclusion A
  let D := Form.pullback (E := E) (F := F) C.retraction B
  have hS : ContMDiff IF IE ∞ S.inclusion := S.closedEmbedding.1.1
  have hBS : B∈deRhamCocycles F N univ (k+1) :=
    pullback_mem_cycles S.inclusion isOpen_univ hR.1 hS.contMDiffOn
      (fun q _ => hR.2.1 (mem_range_self q)) A hA
  have hDS : D∈deRhamCocycles E M U (k+1) :=
    pullback_mem_cycles C.retraction hR.1 isOpen_univ C.retraction_smooth
      (fun _ _ => mem_univ _) B hBS
  have hDelta := cocycle_properties hR.1 (A-D) ((deRhamCocycles E M U (k+1)).sub_mem hA hDS)
  have hZero : (Form.pullback (E := F) (F := E) S.inclusion (A-D) : Form F N (k+1))=0 := by
    change pullbackLinear S.inclusion (A-D)=0
    rw [map_sub]
    change B-Form.pullback (E := F) (F := E) S.inclusion
      (Form.pullback (E := E) (F := F) C.retraction B)=0
    rw [inclusion_retraction_pullback S hR.1 hR.2.1 C B,sub_self]
  obtain ⟨μ,hμ,hd,_⟩ := proposition_6_8 S U (A-D) hR hDelta.1 hDelta.2 hZero
  apply Submodule.subset_span
  exact ⟨μ,hμ,fun p hp => (hd p hp).symm⟩

#print axioms retracts_on_submanifold
#print axioms inclusion_retraction_pullback
#print axioms homotopy_difference_boundary
end CannasHarness.Smooth.Ch06DeRhamRetraction
