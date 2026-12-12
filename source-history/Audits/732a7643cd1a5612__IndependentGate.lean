import CannasHarness.Chapter03ConormalTautologicalComplete
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasConormalTautologicalIndependentGate
open CannasHarness.Smooth Ch03ConormalTautologicalComplete
variable {E F G M N Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
  [TopologicalSpace Z] [ChartedSpace G Z] [IsManifold 𝓘(ℝ,G) ∞ Z]
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)
local notation "IG" => 𝓘(ℝ,G)
local notation "IC" => 𝓘(ℝ,CotangentModel E)
local notation "C" => CotangentBundle E M
local instance : IsManifold IC ∞ C:=Ch02Cotangent.cotangent_manifold

theorem raw_exact_original3_6 (S : ClosedSubmanifold F N E M) :
    tautologicalVanishesOnConormalStatement S:=proposition_3_6 S

omit [FiniteDimensional ℝ G] [IsManifold 𝓘(ℝ,G) ∞ Z] in
theorem raw_any_actual_native_conormal_valued_map
    (S : ClosedSubmanifold F N E M) (f : Z→C) (hf : ContMDiff IG IC ∞ f)
    (hmem : ∀ z : Z,f z∈conormalBundleSet S) :
    Form.pullback (E := G) f (tautologicalForm (E := E) (M := M))=0:=
  conormal_pullback_tautological S f hf hmem

omit [FiniteDimensional ℝ G] [IsManifold 𝓘(ℝ,G) ∞ Z] in
theorem raw_actual_smooth_factor_constructed_not_given
    (S : ClosedSubmanifold F N E M) (f : Z→C) (hf : ContMDiff IG IC ∞ f)
    (hmem : ∀ z : Z,f z∈conormalBundleSet S) :
    ∃ g : Z→N,ContMDiff IG IF ∞ g ∧ S.inclusion ∘ g=(fun z : Z=>(f z).proj):=
  conormal_base_factorization S f hf hmem

theorem raw_empty_original_no_Nonempty [IsEmpty N] (S : ClosedSubmanifold F N E M) :
    tautologicalVanishesOnConormalStatement S:=proposition_3_6 S

omit [FiniteDimensional ℝ G] in
theorem raw_native_canonical_isotropy_no_dimension_hypothesis
    (S : ClosedSubmanifold F N E M) (f : Z→C) (hf : ContMDiff IG IC ∞ f)
    (hmem : ∀ z : Z,f z∈conormalBundleSet S) :
    Form.pullback (E := G) f (canonicalCotangentForm (E := E) (M := M))=0:=
  conormal_pullback_canonical S f hf hmem

omit [FiniteDimensional ℝ G] in
theorem raw_both_literal_tautological_and_minus_d_lambda
    (S : ClosedSubmanifold F N E M) (f : Z→C) (hf : ContMDiff IG IC ∞ f)
    (hmem : ∀ z : Z,f z∈conormalBundleSet S) :
    Form.pullback (E := G) f (tautologicalForm (E := E) (M := M))=0 ∧
      Form.pullback (E := G) f (-(tautologicalForm (E := E) (M := M)).exteriorDerivative)=0:=
  ⟨conormal_pullback_tautological S f hf hmem,conormal_pullback_canonical S f hf hmem⟩

#print axioms raw_exact_original3_6
#print axioms raw_any_actual_native_conormal_valued_map
#print axioms raw_actual_smooth_factor_constructed_not_given
#print axioms raw_empty_original_no_Nonempty
#print axioms raw_native_canonical_isotropy_no_dimension_hypothesis
#print axioms raw_both_literal_tautological_and_minus_d_lambda
end CannasConormalTautologicalIndependentGate
