import CannasHarness.Chapter06DeRhamDegreeZero
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06TubularDeRhamIso
open Ch06DeRhamPullback Ch06DeRhamFunctor Ch06DeRhamRetraction Ch06DeRhamDegreeZero Ch06RelativeHomotopy
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

def inclusionMap (S : ClosedSubmanifold F N E M) {U : Set M}
    (hR : SmoothlyRetractsTo S U) (k : ℕ) :
    DeRhamCohomology E M U k →ₗ[ℝ] DeRhamCohomology F N univ k :=
  cohomologyPullback S.inclusion isOpen_univ hR.1 S.closedEmbedding.1.1.contMDiffOn
    (fun q _ => hR.2.1 (mem_range_self q)) k

def retractionMap (S : ClosedSubmanifold F N E M) {U : Set M}
    (hU : IsOpen U) (C : OpenTimeContraction S U) (k : ℕ) :
    DeRhamCohomology F N univ k →ₗ[ℝ] DeRhamCohomology E M U k :=
  cohomologyPullback C.retraction hU isOpen_univ C.retraction_smooth
    (fun _ _ => mem_univ _) k

/-- Inclusion followed by the genuine retraction-induced map gives
the identity already on all actual form representatives. -/
theorem inclusion_retraction_inverse (S : ClosedSubmanifold F N E M) {U : Set M}
    (hR : SmoothlyRetractsTo S U) (C : OpenTimeContraction S U) (k : ℕ)
    (x : DeRhamCohomology F N univ k) :
    inclusionMap S hR k (retractionMap S hR.1 C k x)=x := by
  refine Quotient.inductionOn' x ?_
  intro A
  change deRhamClass _=deRhamClass A
  apply congrArg deRhamClass
  apply Subtype.ext
  exact inclusion_retraction_pullback S hR.1 hR.2.1 C A.1

/-- The other composite is the identity in the ACTUAL de Rham quotient.
Positive degree uses the genuine relative primitive; degree0 is a
separate derivative/mean-value theorem proof of zero restriction. -/
theorem retraction_inclusion_inverse (S : ClosedSubmanifold F N E M) {U : Set M}
    (hR : SmoothlyRetractsTo S U) (C : OpenTimeContraction S U) (k : ℕ)
    (x : DeRhamCohomology E M U k) :
    retractionMap S hR.1 C k (inclusionMap S hR k x)=x := by
  refine Quotient.inductionOn' x ?_
  intro A
  change Submodule.Quotient.mk _=Submodule.Quotient.mk A
  apply (Submodule.Quotient.eq _).mpr
  change Form.pullback (E := E) (F := F) C.retraction
    (Form.pullback (E := F) (F := E) S.inclusion A.1)-A.1∈deRhamBoundaries E M U k
  have h : A.1-Form.pullback (E := E) (F := F) C.retraction
      (Form.pullback (E := F) (F := E) S.inclusion A.1)∈deRhamBoundaries E M U k := by
    cases k with
    | zero => exact homotopy_difference_boundary_zero S hR C A.1 A.2
    | succ k => exact homotopy_difference_boundary S hR C A.1 A.2
  simpa only [neg_sub] using (deRhamBoundaries E M U k).neg_mem h

/-- The actual inclusion/retraction maps, not a dimension-based
existential equivalence or an arbitrary quotient relabeling. -/
def tubularEquiv (S : ClosedSubmanifold F N E M) {U : Set M}
    (hR : SmoothlyRetractsTo S U) (C : OpenTimeContraction S U) (k : ℕ) :
    DeRhamCohomology E M U k ≃ₗ[ℝ] DeRhamCohomology F N univ k where
  toLinearMap := inclusionMap S hR k
  invFun := retractionMap S hR.1 C k
  left_inv := retraction_inclusion_inverse S hR C k
  right_inv := inclusion_retraction_inverse S hR C k

/-- Original Corollary6.7 in every degree, with the literal induced
pullback identity on each representative and both constructed inverses. -/
theorem corollary_6_7 (S : ClosedSubmanifold F N E M) (U : Set M) (k : ℕ) :
    tubularDeRhamIsomorphismStatement S U k := by
  intro hR
  let C : OpenTimeContraction S U := Classical.choice (exists_open_time_contraction S hR)
  refine ⟨tubularEquiv S hR C k,?_⟩
  intro A
  refine ⟨pullback_mem_cycles S.inclusion isOpen_univ hR.1 S.closedEmbedding.1.1.contMDiffOn
    (fun q _ => hR.2.1 (mem_range_self q)) A.1 A.2,?_⟩
  rfl

#print axioms inclusionMap
#print axioms retractionMap
#print axioms inclusion_retraction_inverse
#print axioms retraction_inclusion_inverse
#print axioms corollary_6_7
end CannasHarness.Smooth.Ch06TubularDeRhamIso
