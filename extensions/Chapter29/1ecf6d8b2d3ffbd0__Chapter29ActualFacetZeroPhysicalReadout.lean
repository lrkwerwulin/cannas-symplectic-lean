import CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
import Mathlib.LinearAlgebra.Dual.Lemmas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Module
open scoped BigOperators
namespace CannasHarness.Chapter29ActualFacetZeroPhysicalReadout
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativeRestrictedMoment
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)

/-- The same affine value on all real directions, before restricting
it to the original real normal kernel. -/
def facetAffineAlgebraicDual (z : ↥A.indices → ℂ) : Module.Dual ℝ (↥A.indices → ℝ) where
  toFun := facetAffineValue A z
  map_add' _ _ := by
    simp only [facetAffineValue,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [facetAffineValue,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_assoc]

theorem facetRealNormalLinear_single (i : ↥A.indices) :
    facetRealNormalLinear A (((Pi.basisFun ℝ (↥A.indices)) i)) = realRow (A.rows i.val) := by
  classical
  change (∑ j, ((Pi.basisFun ℝ (↥A.indices)) i) j • realRow (A.rows j.val)) = _
  simp [Pi.basisFun_apply,Pi.single_apply,ite_smul]

theorem facetAffineAlgebraicDual_single (z : ↥A.indices → ℂ) (i : ↥A.indices) :
    facetAffineAlgebraicDual A z (((Pi.basisFun ℝ (↥A.indices)) i)) =
      A.bounds i.val - Complex.normSq (z i) / 2 := by
  classical
  change (∑ j, ((Pi.basisFun ℝ (↥A.indices)) i) j * (A.bounds j.val - Complex.normSq (z j) / 2)) = _
  simp [Pi.basisFun_apply,Pi.single_apply,ite_mul]

/-- Recover a true physical covector at an actual native restricted
zero. The actual ambient affine covector annihilates precisely the
kernel on which it is restricted, so it lies in the range of the
dual of the literal original real normal map. Each original unit
direction then gives the original squared-radius relation. -/
theorem facetRestrictedMoment_zero_iff_exists_physical_graph (z : ↥A.indices → ℂ) :
    facetRestrictedMoment A z = 0 ↔ ∃ q : V, facetFeasibleCovectorGraph A z q := by
  classical
  constructor
  · intro hz
    have hZero := (facetRestrictedMoment_zero_iff A z).mp hz
    let N := facetRealNormalLinear A
    let a := facetAffineAlgebraicDual A z
    have hAnn : a ∈ N.ker.dualAnnihilator := by
      apply (Submodule.mem_dualAnnihilator _).mpr
      intro v hv
      exact hZero v hv
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hAnn
    obtain ⟨g,hg⟩ := hAnn
    let q : V := g.toContinuousLinearMap
    have hr (i : ↥A.indices) : Complex.normSq (z i) =
        2 * (A.bounds i.val - q (realRow (A.rows i.val))) := by
      have hi := DFunLike.congr_fun hg (((Pi.basisFun ℝ (↥A.indices)) i))
      change q (facetRealNormalLinear A (((Pi.basisFun ℝ (↥A.indices)) i))) =
        facetAffineAlgebraicDual A z (((Pi.basisFun ℝ (↥A.indices)) i)) at hi
      rw [facetRealNormalLinear_single,facetAffineAlgebraicDual_single] at hi
      linarith
    refine ⟨q,?_,hr⟩
    rw [A.carrier]
    intro i hi
    change q (realRow (A.rows i)) ≤ A.bounds i
    let j : ↥A.indices := ⟨i,hi⟩
    change q (realRow (A.rows j.val)) ≤ A.bounds j.val
    linarith [Complex.normSq_nonneg (z j),hr j]
  · rintro ⟨q,hq⟩
    exact (facetRestrictedMoment_zero_iff A z).mpr (facetFeasibleGraph_native_zero A z q hq)

theorem facetLevel_iff_exists_physical_graph (z : ↥A.indices → ℂ) :
    facetAffineKernelLevel A z ↔ ∃ q : V, facetFeasibleCovectorGraph A z q :=
  (facetRestrictedMoment_zero_iff A z).symm.trans
    (facetRestrictedMoment_zero_iff_exists_physical_graph A z)

/-- Compactness rules out two distinct physical covectors with the
same feasible radii. Otherwise their difference annihilates every
chosen row and an entire genuine affine line remains in the carrier. -/
theorem facetFeasibleCovectorGraph_unique (hP : IsCompact P) (z : ↥A.indices → ℂ)
    (q q' : V) (hq : facetFeasibleCovectorGraph A z q)
    (hq' : facetFeasibleCovectorGraph A z q') : q = q' := by
  classical
  by_contra hne
  let d : V := q'-q
  have hd : d ≠ 0 := fun h ↦ hne (sub_eq_zero.mp h).symm
  have h0 (i : ↥A.indices) : d (realRow (A.rows i.val)) = 0 := by
    change q' (realRow (A.rows i.val)) - q (realRow (A.rows i.val)) = 0
    linarith [hq.2 i,hq'.2 i]
  have hLine (t : ℝ) : q + t • d ∈ P := by
    have hPq : q ∈ finiteHalfspacePolytope (realRow ∘ A.rows) A.bounds A.indices := A.carrier ▸ hq.1
    rw [A.carrier]
    intro i hi
    change q (realRow (A.rows i)) + t * d (realRow (A.rows i)) ≤ A.bounds i
    rw [h0 ⟨i,hi⟩,mul_zero,add_zero]
    exact hPq i hi
  have hn : ∃ u : K → ℝ, d u ≠ 0 := by
    by_contra! h
    exact hd (ContinuousLinearMap.ext h)
  obtain ⟨u,hu⟩ := hn
  let e : V →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ u
  obtain ⟨b,hb⟩ := (hP.image e.continuous).bddAbove
  let t : ℝ := (b-q u+1)/d u
  have htb : e (q+t•d) ≤ b := hb ⟨q+t•d,hLine t,rfl⟩
  change q u + t * d u ≤ b at htb
  rw [show t*d u = b-q u+1 from div_mul_cancel₀ _ hu] at htb
  linarith

/-- Actual unique moment readout on the literal original zero level
in the compact case, not an additional feasibility witness. -/
def facetPhysicalMomentAtZero (z : facetLevel A) : V :=
  Classical.choose ((facetLevel_iff_exists_physical_graph A z.val).mp z.property)

theorem facetPhysicalMomentAtZero_graph (z : facetLevel A) :
    facetFeasibleCovectorGraph A z.val (facetPhysicalMomentAtZero A z) :=
  Classical.choose_spec ((facetLevel_iff_exists_physical_graph A z.val).mp z.property)

theorem facetPhysicalMomentAtZero_eq_of_graph (hP : IsCompact P) (z : facetLevel A) (q : V)
    (hq : facetFeasibleCovectorGraph A z.val q) :
    facetPhysicalMomentAtZero A z = q :=
  facetFeasibleCovectorGraph_unique A hP z.val _ q (facetPhysicalMomentAtZero_graph A z) hq

#print axioms facetRestrictedMoment_zero_iff_exists_physical_graph
#print axioms facetLevel_iff_exists_physical_graph
#print axioms facetFeasibleCovectorGraph_unique
#print axioms facetPhysicalMomentAtZero_graph
#print axioms facetPhysicalMomentAtZero_eq_of_graph
end CannasHarness.Chapter29ActualFacetZeroPhysicalReadout
