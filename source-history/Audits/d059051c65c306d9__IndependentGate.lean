import CannasHarness.Chapter06TubularDeRhamIso
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasCor67IndependentGate
open CannasHarness.Smooth
open Ch06DeRhamFunctor Ch06DeRhamRetraction Ch06DeRhamDegreeZero
open Ch06TubularDeRhamIso Ch06RelativeHomotopy
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem raw_archived_statement (S : ClosedSubmanifold F N E M) (U : Set M) (k : ℕ) :
    tubularDeRhamIsomorphismStatement S U k :=
  corollary_6_7 S U k

/-- Exactly the original closed-strip contraction is given. Inverse
maps, primitive, quotient equivalence and an open-time contraction
are all constructed rather than supplied. -/
theorem raw_closed_strip (S : ClosedSubmanifold F N E M) (U : Set M)
    (hU : IsOpen U) (hSU : range S.inclusion⊆U) (r : M → N) (H : M×ℝ → M)
    (hr : ContMDiffOn IE IF ∞ r U)
    (hH : ContMDiffOn (ModelWithCorners.prod IE IR) IE ∞ H (U ×ˢ Icc (0 : ℝ) 1))
    (hEnd : ∀ p∈U, H (p,0)=S.inclusion (r p) ∧ H (p,1)=p)
    (hStay : ∀ p∈U, ∀ t∈Icc (0 : ℝ) 1, H (p,t)∈U)
    (hFix : ∀ q : N, ∀ t∈Icc (0 : ℝ) 1, H (S.inclusion q,t)=S.inclusion q)
    (k : ℕ) :
    ∃ e : DeRhamCohomology E M U k ≃ₗ[ℝ] DeRhamCohomology F N univ k,
      ∀ A : deRhamCocycles E M U k,
        ∃ h : Form.pullback (E := F) (F := E) S.inclusion A.1∈deRhamCocycles F N univ k,
          e (deRhamClass A)=deRhamClass ⟨Form.pullback (E := F) (F := E) S.inclusion A.1,h⟩ :=
  corollary_6_7 S U k ⟨hU,hSU,r,H,hr,hH,hEnd,hStay,hFix⟩

omit [FiniteDimensional ℝ E] in
theorem raw_inclusion_on_representative (S : ClosedSubmanifold F N E M) {U : Set M}
    (hR : SmoothlyRetractsTo S U) (k : ℕ) (A : deRhamCocycles E M U k) :
    ∃ h : Form.pullback (E := F) (F := E) S.inclusion A.1∈deRhamCocycles F N univ k,
      inclusionMap S hR k (deRhamClass A)=
        deRhamClass ⟨Form.pullback (E := F) (F := E) S.inclusion A.1,h⟩ := by
  refine ⟨pullback_mem_cycles S.inclusion isOpen_univ hR.1 S.closedEmbedding.1.1.contMDiffOn
    (fun q _ => hR.2.1 (mem_range_self q)) A.1 A.2,?_⟩
  rfl

omit [FiniteDimensional ℝ F] in
theorem raw_retraction_on_representative (S : ClosedSubmanifold F N E M) {U : Set M}
    (hR : SmoothlyRetractsTo S U) (C : OpenTimeContraction S U) (k : ℕ)
    (A : deRhamCocycles F N univ k) :
    ∃ h : Form.pullback (E := E) (F := F) C.retraction A.1∈deRhamCocycles E M U k,
      retractionMap S hR.1 C k (deRhamClass A)=
        deRhamClass ⟨Form.pullback (E := E) (F := F) C.retraction A.1,h⟩ := by
  refine ⟨pullback_mem_cycles C.retraction hR.1 isOpen_univ C.retraction_smooth
    (fun _ _ => mem_univ _) A.1 A.2,?_⟩
  rfl

theorem raw_inclusion_retraction_inverse (S : ClosedSubmanifold F N E M) {U : Set M}
    (hR : SmoothlyRetractsTo S U) (C : OpenTimeContraction S U) (k : ℕ)
    (x : DeRhamCohomology F N univ k) :
    inclusionMap S hR k (retractionMap S hR.1 C k x)=x :=
  inclusion_retraction_inverse S hR C k x

theorem raw_retraction_inclusion_inverse (S : ClosedSubmanifold F N E M) {U : Set M}
    (hR : SmoothlyRetractsTo S U) (C : OpenTimeContraction S U) (k : ℕ)
    (x : DeRhamCohomology E M U k) :
    retractionMap S hR.1 C k (inclusionMap S hR k x)=x :=
  retraction_inclusion_inverse S hR C k x

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The class equality uses precisely the actual boundary submodule. -/
theorem raw_exact_boundary_equivalence (U : Set M) (k : ℕ)
    (A B : deRhamCocycles E M U k) :
    (deRhamClass A : DeRhamCohomology E M U k)=deRhamClass B ↔
      A.1-B.1∈deRhamBoundaries E M U k :=
  Ch06CohomologyQuotientMap.class_eq_iff
    (deRhamCocycles E M U k) (deRhamBoundaries E M U k) A B

omit [FiniteDimensional ℝ F] in
/-- In degree0 the homotopy difference is literally zero on U; it is
not represented as an exterior derivative of a negative-degree form. -/
theorem raw_degree_zero (S : ClosedSubmanifold F N E M) {U : Set M}
    (hR : SmoothlyRetractsTo S U) (A : deRhamCocycles E M U 0) :
    ∃ C : OpenTimeContraction S U,
      A.1-Form.pullback (E := E) (F := F) C.retraction
        (Form.pullback (E := F) (F := E) S.inclusion A.1)∈deRhamBoundaries E M U 0 := by
  let C := Classical.choice (exists_open_time_contraction S hR)
  exact ⟨C,homotopy_difference_boundary_zero S hR C A.1 A.2⟩

theorem raw_degree_one (S : ClosedSubmanifold F N E M) {U : Set M}
    (hR : SmoothlyRetractsTo S U) (A : deRhamCocycles E M U 1) :
    ∃ C : OpenTimeContraction S U,
      A.1-Form.pullback (E := E) (F := F) C.retraction
        (Form.pullback (E := F) (F := E) S.inclusion A.1)∈deRhamBoundaries E M U 1 := by
  let C := Classical.choice (exists_open_time_contraction S hR)
  exact ⟨C,homotopy_difference_boundary S hR C A.1 A.2⟩

theorem raw_degree_two (S : ClosedSubmanifold F N E M) {U : Set M}
    (hR : SmoothlyRetractsTo S U) (A : deRhamCocycles E M U 2) :
    ∃ C : OpenTimeContraction S U,
      A.1-Form.pullback (E := E) (F := F) C.retraction
        (Form.pullback (E := F) (F := E) S.inclusion A.1)∈deRhamBoundaries E M U 2 := by
  let C := Classical.choice (exists_open_time_contraction S hR)
  exact ⟨C,homotopy_difference_boundary S hR C A.1 A.2⟩

theorem raw_zero_isomorphism (S : ClosedSubmanifold F N E M) (U : Set M) :
    tubularDeRhamIsomorphismStatement S U 0 := corollary_6_7 S U 0

theorem raw_two_isomorphism (S : ClosedSubmanifold F N E M) (U : Set M) :
    tubularDeRhamIsomorphismStatement S U 2 := corollary_6_7 S U 2

#print axioms raw_archived_statement
#print axioms raw_closed_strip
#print axioms raw_inclusion_on_representative
#print axioms raw_retraction_on_representative
#print axioms raw_inclusion_retraction_inverse
#print axioms raw_retraction_inclusion_inverse
#print axioms raw_exact_boundary_equivalence
#print axioms raw_degree_zero
#print axioms raw_degree_one
#print axioms raw_degree_two
#print axioms raw_zero_isomorphism
#print axioms raw_two_isomorphism
end CannasCor67IndependentGate
