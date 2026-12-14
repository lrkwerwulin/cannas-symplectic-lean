import CannasHarness.Chapter24WeightedFiniteCoordinateChart
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! Cannas §24.5, all weights one. The literal projective orbit space has the original
pivot charts with no residual quotient. On their full intersections the actual transition
is the complex coordinate ratio, including repeated pivots and the dimension-zero case. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

noncomputable section
open Set Topology
open scoped ContDiff
namespace CannasHarness.Chapter24ActualOrdinaryProjectivePivots

open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24WeightedFiniteCoordinateChart

abbrev ordinaryWeights (n : ℕ) : Fin n → ℕ := fun _ ↦ 1
abbrev ActualOrdinaryProjective (n : ℕ) := ComplexProjectiveQuotient (ordinaryWeights (n + 1))

variable {n : ℕ}

/-- Over all-one weights there is no residual identification on any original affine slice. -/
theorem ordinaryResidualScale_eq (i : Fin (n + 1)) (g : Residual (ordinaryWeights (n + 1)) i)
    (a : Transverse i) : residualScale (ordinaryWeights (n + 1)) i g a = a := by
  have hg : ((g.val : ℂˣ) : ℂ) = 1 := by
    simpa using (mem_rootsOfUnity' 1 g.val).mp g.property
  funext j
  change (((g.val : ℂˣ) : ℂ) ^ 1) * a j = a j
  rw [hg, one_pow, one_mul]

private def ordinaryUnquotient (i : Fin (n + 1)) :
    ResidualQuotient (ordinaryWeights (n + 1)) i → Transverse i := by
  letI := residualAction (ordinaryWeights (n + 1)) i
  refine Quotient.lift id ?_
  intro a b h
  change ∃ g : Residual (ordinaryWeights (n + 1)) i,
    residualScale (ordinaryWeights (n + 1)) i g b = a at h
  obtain ⟨g,hg⟩ := h
  exact hg.symm.trans (ordinaryResidualScale_eq i g b)

private theorem ordinaryUnquotient_continuous (i : Fin (n + 1)) :
    Continuous (ordinaryUnquotient i) := by
  letI := residualAction (ordinaryWeights (n + 1)) i
  exact continuous_id.quotient_lift _

/-- The original pivot-one slice, now with no remaining finite quotient. -/
def ordinaryPivotParam (i : Fin (n + 1)) :
    Transverse i ≃ₜ coordinatePatch (ordinaryWeights (n + 1)) i := by
  let e : Transverse i ≃ₜ ResidualQuotient (ordinaryWeights (n + 1)) i := {
    toFun := residualMk (ordinaryWeights (n + 1)) i
    invFun := ordinaryUnquotient i
    left_inv := fun _ ↦ rfl
    right_inv := by
      letI := residualAction (ordinaryWeights (n + 1)) i
      exact fun q ↦ Quotient.inductionOn q fun _ ↦ rfl
    continuous_toFun := continuous_quot_mk
    continuous_invFun := ordinaryUnquotient_continuous i }
  exact e.trans (weightedCoordinateChart (ordinaryWeights (n + 1)) i Nat.one_pos)

theorem ordinaryPivotParam_value (i : Fin (n + 1)) (a : Transverse i) :
    ordinaryPivotParam i a = slicePoint (ordinaryWeights (n + 1)) i a := rfl

def ordinaryPivotPoint (i : Fin (n + 1)) (a : Transverse i) : ActualOrdinaryProjective n :=
  complexQuotientMk (ordinaryWeights (n + 1)) (sliceVector i a)

theorem ordinaryPivotPoint_openEmbedding (i : Fin (n + 1)) :
    IsOpenEmbedding (ordinaryPivotPoint i) :=
  (coordinatePatch_isOpen (ordinaryWeights (n + 1)) i).isOpenEmbedding_subtypeVal.comp
    (ordinaryPivotParam i).isOpenEmbedding

theorem ordinaryPivotPoint_range (i : Fin (n + 1)) :
    range (ordinaryPivotPoint i) = coordinatePatch (ordinaryWeights (n + 1)) i := by
  ext q
  constructor
  · rintro ⟨a,rfl⟩
    exact (ordinaryPivotParam i a).property
  · intro h
    obtain ⟨a,ha⟩ := (ordinaryPivotParam i).surjective ⟨q,h⟩
    exact ⟨a,congrArg Subtype.val ha⟩

/-- The original open pivot charts on the pre-existing quotient topology, with literal
unnormalized-coordinate affine inverse. No transported topology is used. -/
def ordinaryPivotChart (i : Fin (n + 1)) :
    OpenPartialHomeomorph (ActualOrdinaryProjective n) (Transverse i) :=
  ((ordinaryPivotPoint_openEmbedding i).toOpenPartialHomeomorph (ordinaryPivotPoint i)).symm

@[simp] theorem ordinaryPivotChart_source (i : Fin (n + 1)) :
    (ordinaryPivotChart i).source = coordinatePatch (ordinaryWeights (n + 1)) i := by
  unfold ordinaryPivotChart
  rw [OpenPartialHomeomorph.symm_source, Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target,
    ordinaryPivotPoint_range]

@[simp] theorem ordinaryPivotChart_target (i : Fin (n + 1)) :
    (ordinaryPivotChart i).target = univ := rfl

@[simp] theorem ordinaryPivotChart_symm_apply (i : Fin (n + 1)) (a : Transverse i) :
    (ordinaryPivotChart i).symm a = ordinaryPivotPoint i a := rfl

/-- Literal coordinate ratios of a nonzero vector, on its usual pivot-open domain. -/
def ordinaryVectorRatios (i : Fin (n + 1)) (z : NonzeroVector (n + 1)) : Transverse i :=
  fun j ↦ z.val j.val / z.val i

theorem ordinaryPivotPoint_vectorRatios (i : Fin (n + 1)) (z : NonzeroVector (n + 1))
    (hz : z.val i ≠ 0) :
    ordinaryPivotPoint i (ordinaryVectorRatios i z) =
      complexQuotientMk (ordinaryWeights (n + 1)) z := by
  letI := complexNonzeroAction (ordinaryWeights (n + 1))
  apply Quotient.sound
  refine MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr
    ⟨Units.mk0 (z.val i)⁻¹ (inv_ne_zero hz), Subtype.ext ?_⟩)
  funext k
  change ((z.val i)⁻¹ : ℂ)^1 * z.val k = (sliceVector i (ordinaryVectorRatios i z)).val k
  rw [pow_one]
  by_cases hk : k = i
  · subst k
    rw [sliceVector_pivot,inv_mul_cancel₀ hz]
  · rw [sliceVector_transverse i _ k hk]
    change (z.val i)⁻¹ * z.val k = z.val k / z.val i
    rw [div_eq_mul_inv,mul_comm]

theorem ordinaryPivotChart_mk (i : Fin (n + 1)) (z : NonzeroVector (n + 1))
    (hz : z.val i ≠ 0) :
    ordinaryPivotChart i (complexQuotientMk (ordinaryWeights (n + 1)) z) =
      ordinaryVectorRatios i z := by
  rw [← ordinaryPivotPoint_vectorRatios i z hz]
  exact (ordinaryPivotPoint_openEmbedding i).toOpenPartialHomeomorph_left_inv (ordinaryPivotPoint i)

/-- The complete domain of the change from pivot i to pivot j, in actual i-affine coordinates. -/
def ordinaryRatioDomain (i j : Fin (n + 1)) : Set (Transverse i) :=
  {a | (sliceVector i a).val j ≠ 0}

theorem ordinaryRatioDomain_open (i j : Fin (n + 1)) :
    IsOpen (ordinaryRatioDomain i j) :=
  isOpen_ne_fun ((continuous_apply j).comp (continuous_subtype_val.comp (continuous_sliceVector i)))
    continuous_const

/-- Genuine full overlap transition, no choices of logarithmic branch. -/
def ordinaryRatioTransition (i j : Fin (n + 1)) (a : Transverse i) : Transverse j :=
  ordinaryVectorRatios j (sliceVector i a)

theorem ordinaryPivotTransition_source (i j : Fin (n + 1)) :
    ((ordinaryPivotChart i).symm.trans (ordinaryPivotChart j)).source =
      ordinaryRatioDomain i j := by
  rw [OpenPartialHomeomorph.trans_source]
  ext a
  change (a ∈ (ordinaryPivotChart i).target ∧ ordinaryPivotPoint i a ∈
    (ordinaryPivotChart j).source) ↔ (sliceVector i a).val j ≠ 0
  rw [ordinaryPivotChart_target,ordinaryPivotChart_source]
  simpa only [Set.mem_univ,true_and] using (show ordinaryPivotPoint i a ∈
    coordinatePatch (ordinaryWeights (n + 1)) j ↔ (sliceVector i a).val j ≠ 0 from
    mem_coordinatePatch_mk_iff _ _ _)

theorem ordinaryPivotTransition_eq (i j : Fin (n + 1)) :
    EqOn (((ordinaryPivotChart i).symm.trans (ordinaryPivotChart j)) : Transverse i → Transverse j)
      (ordinaryRatioTransition i j) (ordinaryRatioDomain i j) := by
  intro a ha
  rw [OpenPartialHomeomorph.trans_apply,ordinaryPivotChart_symm_apply]
  exact ordinaryPivotChart_mk j (sliceVector i a) ha

private theorem ordinaryCoordinate_contDiff (i k : Fin (n + 1)) :
    ContDiff ℂ ω (fun a : Transverse i ↦ (sliceVector i a).val k) := by
  by_cases hk : k = i
  · subst k
    simpa only [sliceVector_pivot] using
      (contDiff_const : ContDiff ℂ ω (fun _ : Transverse i ↦ (1 : ℂ)))
  · simpa only [sliceVector_transverse i _ k hk] using
      (contDiff_apply ℂ ℂ (⟨k,hk⟩ : {j : Fin (n + 1) // j ≠ i}) :
        ContDiff ℂ ω (fun a : Transverse i ↦ a ⟨k,hk⟩))

/-- On the full nonzero-denominator overlap the actual ratios are complex analytic. -/
theorem ordinaryRatioTransition_contDiff (i j : Fin (n + 1)) :
    ContDiffOn ℂ ω (ordinaryRatioTransition i j) (ordinaryRatioDomain i j) := by
  apply contDiffOn_pi.2
  intro k
  exact (ordinaryCoordinate_contDiff i k.val).contDiffOn.div
    (ordinaryCoordinate_contDiff i j).contDiffOn (fun _ ha ↦ ha)

theorem ordinaryPivotTransition_contDiff (i j : Fin (n + 1)) :
    ContDiffOn ℂ ω (((ordinaryPivotChart i).symm.trans (ordinaryPivotChart j)) :
      Transverse i → Transverse j) ((ordinaryPivotChart i).symm.trans (ordinaryPivotChart j)).source := by
  rw [ordinaryPivotTransition_source]
  exact (ordinaryRatioTransition_contDiff i j).congr (ordinaryPivotTransition_eq i j)

theorem ordinaryPivotTransition_analytic (i j : Fin (n + 1)) :
    AnalyticOnNhd ℂ (((ordinaryPivotChart i).symm.trans (ordinaryPivotChart j)) :
      Transverse i → Transverse j) (ordinaryRatioDomain i j) := by
  have h := ordinaryPivotTransition_contDiff i j
  rw [ordinaryPivotTransition_source] at h
  exact (ordinaryRatioDomain_open i j).analyticOn_iff_analyticOnNhd.mp h.analyticOn

#print axioms ordinaryResidualScale_eq
#print axioms ordinaryPivotParam
#print axioms ordinaryPivotPoint_openEmbedding
#print axioms ordinaryPivotChart
#print axioms ordinaryPivotChart_mk
#print axioms ordinaryPivotTransition_source
#print axioms ordinaryPivotTransition_eq
#print axioms ordinaryPivotTransition_analytic
end CannasHarness.Chapter24ActualOrdinaryProjectivePivots
