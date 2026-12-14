import CannasHarness.Chapter16ActualComplexLinearProjectiveAutomorphism
import CannasHarness.Chapter16ActualProjectiveCoordinateHyperplaneNative

/-! Every nonzero homogeneous complex linear equation cuts the actual
closed analytic projective hyperplane. The unitary selected from the exact
normal completion is used in the actual embedding, not only in the formula. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
noncomputable section
open Set Function ChartedSpace IsManifold Topology
open scoped Topology ContDiff Manifold BigOperators ComplexConjugate
namespace CannasHarness.Ch16ProjectiveLinearHyperplane

open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24WeightedFiniteCoordinateChart Chapter24ActualOrdinaryProjectivePivots
  Chapter24ActualOrdinaryProjectiveAtlas Ch16ProjectiveHyperplane

variable {d : ℕ}
local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "IC" => fun d : ℕ => 𝓘(ℂ,V d)

def actualNormalUnitary {m : ℕ} (c : V (m+1)) (hc : c ≠ 0) : V (m+1) ≃L[ℂ] V (m+1) :=
  Classical.choose (exists_projectiveUnitary_normal_completion c hc)

theorem actualNormalUnitary_preserves {m : ℕ} (c : V (m+1)) (hc : c ≠ 0) :
    PreservesHomogeneousHermitian (actualNormalUnitary c hc) :=
  (Classical.choose_spec (exists_projectiveUnitary_normal_completion c hc)).1

theorem actualNormalUnitary_zeroPosition {m : ℕ} (c : V (m+1)) (hc : c ≠ 0) :
    actualNormalUnitary c hc (Pi.single (0 : Fin (m+1)) (1 : ℂ)) =
      (↑((homogeneousNormalNorm c)⁻¹) : ℂ) • c :=
  (Classical.choose_spec (exists_projectiveUnitary_normal_completion c hc)).2

private theorem homogeneousZero_respects (c : V (d+1)) (z w : NonzeroVector (d+1))
    (h : letI := complexNonzeroAction (ordinaryWeights (d+1))
         MulAction.orbitRel ℂˣ (NonzeroVector (d+1)) z w) :
    (homogeneousHermitian c z.val = 0) = (homogeneousHermitian c w.val = 0) := by
  letI := complexNonzeroAction (ordinaryWeights (d+1))
  obtain ⟨a,ha⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
  have he : z.val = a.val • w.val := by
    funext k
    have ht := congrFun (congrArg Subtype.val ha) k
    change a.val ^ 1 * w.val k = z.val k at ht
    change z.val k = a.val * w.val k
    simpa only [pow_one] using ht.symm
  apply propext
  rw [he,homogeneousHermitian,map_smul,inner_smul_right]
  simp only [mul_eq_zero, Units.ne_zero, false_or]
  rfl

/-- The actual zero locus of the given homogeneous linear polynomial,
independent of the representative by the genuine unit-scaling relation. -/
def actualProjectiveHomogeneousZero (c : V (d+1)) : Set (Q d) := by
  letI := complexNonzeroAction (ordinaryWeights (d+1))
  exact Quotient.lift (fun z => homogeneousHermitian c z.val = 0) (homogeneousZero_respects c)

theorem actualProjectiveHomogeneousZero_mk (c : V (d+1)) (z : NonzeroVector (d+1)) :
    complexQuotientMk (ordinaryWeights (d+1)) z ∈ actualProjectiveHomogeneousZero c ↔
      ∑ j, conj (c j) * z.val j = 0 := by
  change homogeneousHermitian c z.val = 0 ↔ _
  rw [homogeneousHermitian_finite]

def actualProjectiveLinearHyperplaneInclusion
    (c : V (d+1+1)) (hc : c ≠ 0) : Q d → Q (d+1) :=
  actualProjectiveLinearMap (actualNormalUnitary c hc) ∘ actualProjectiveCoordinateHyperplane d

/-- The zero-locus description before taking the two explicit images. -/
theorem actualProjectiveLinearHyperplane_preimage
    (c : V (d+1+1)) (hc : c ≠ 0) :
    actualProjectiveLinearMap (actualNormalUnitary c hc) ⁻¹' actualProjectiveHomogeneousZero c =
      range (actualProjectiveCoordinateHyperplane d) := by
  rw [actualProjectiveCoordinateHyperplane_range]
  ext q
  refine Quotient.inductionOn q (fun z => ?_)
  change actualProjectiveLinearMap (actualNormalUnitary c hc)
    (complexQuotientMk (ordinaryWeights (d+1+1)) z) ∈ actualProjectiveHomogeneousZero c ↔
    ¬ complexQuotientMk (ordinaryWeights (d+1+1)) z ∈
      (ordinaryStdChart (0 : Fin (d+1+1))).source
  rw [actualProjectiveLinearMap_mk,actualProjectiveHomogeneousZero_mk,
    ordinaryStdChart_source,mem_coordinatePatch_mk_iff,not_ne_iff]
  exact projectiveUnitary_normal_zero_iff c hc (actualNormalUnitary c hc)
    (actualNormalUnitary_preserves c hc) (actualNormalUnitary_zeroPosition c hc) z.val

theorem actualProjectiveLinearHyperplane_range (c : V (d+1+1)) (hc : c ≠ 0) :
    range (actualProjectiveLinearHyperplaneInclusion c hc) = actualProjectiveHomogeneousZero c := by
  unfold actualProjectiveLinearHyperplaneInclusion
  rw [range_comp, ← actualProjectiveLinearHyperplane_preimage c hc]
  exact image_preimage_eq _ (actualProjectiveLinearHomeomorph (actualNormalUnitary c hc)).surjective

theorem actualProjectiveLinearHyperplane_isClosedEmbedding (c : V (d+1+1)) (hc : c ≠ 0) :
    IsClosedEmbedding (actualProjectiveLinearHyperplaneInclusion c hc) :=
  (actualProjectiveLinearHomeomorph (actualNormalUnitary c hc)).isClosedEmbedding.comp
    (actualProjectiveCoordinateHyperplane_isClosedEmbedding d)

theorem actualProjectiveHomogeneousZero_closed (c : V (d+1+1)) (hc : c ≠ 0) :
    IsClosed (actualProjectiveHomogeneousZero c) := by
  rw [← actualProjectiveLinearHyperplane_range c hc]
  exact (actualProjectiveLinearHyperplane_isClosedEmbedding c hc).isClosed_range

@[reducible] local instance instNormalProjectiveAtlas (n : ℕ) : ChartedSpace (V n) (Q n) :=
  actualOrdinaryProjectiveChartedSpace n
local instance (n : ℕ) : IsManifold (IC n) ω (Q n) := actualOrdinaryProjective_isManifold n

theorem actualProjectiveLinearHyperplane_analytic (c : V (d+1+1)) (hc : c ≠ 0) :
    ContMDiff (IC d) (IC (d+1)) ω (actualProjectiveLinearHyperplaneInclusion c hc) :=
  (actualProjectiveLinearMap_analytic (actualNormalUnitary c hc)).comp
    (actualProjectiveCoordinateHyperplane_analytic d)

/-- True adapted target chart, obtained by composing the original
pivot with the inverse of the genuine projective unitary. -/
def actualProjectiveNormalAdaptedChart
    (c : V (d+1+1)) (hc : c ≠ 0) (i : Fin (d+1)) :
    OpenPartialHomeomorph (Q (d+1)) (V (d+1)) :=
  (actualProjectiveLinearHomeomorph (actualNormalUnitary c hc)).symm.transOpenPartialHomeomorph
    (ordinaryStdChart i.succ)

theorem actualProjectiveNormalAdaptedChart_map
    (c : V (d+1+1)) (hc : c ≠ 0) (i : Fin (d+1)) (q : Q (d+1)) :
    actualProjectiveNormalAdaptedChart c hc i
        (actualProjectiveLinearMap (actualNormalUnitary c hc) q) = ordinaryStdChart i.succ q := by
  change ordinaryStdChart i.succ (actualProjectiveLinearMap (actualNormalUnitary c hc).symm
    (actualProjectiveLinearMap (actualNormalUnitary c hc) q)) = _
  rw [actualProjectiveLinearMap_symm_apply]

theorem actualProjectiveNormalAdaptedChart_source
    (c : V (d+1+1)) (hc : c ≠ 0) (i : Fin (d+1)) (q : Q (d+1)) :
    actualProjectiveLinearMap (actualNormalUnitary c hc) q ∈
        (actualProjectiveNormalAdaptedChart c hc i).source ↔ q ∈ (ordinaryStdChart i.succ).source := by
  change actualProjectiveLinearMap (actualNormalUnitary c hc).symm
    (actualProjectiveLinearMap (actualNormalUnitary c hc) q) ∈ (ordinaryStdChart i.succ).source ↔ _
  rw [actualProjectiveLinearMap_symm_apply]

theorem actualProjectiveNormalAdaptedChart_hyperplane
    (c : V (d+1+1)) (hc : c ≠ 0) (i : Fin (d+1)) :
    actualProjectiveNormalAdaptedChart c hc i ''
      (actualProjectiveHomogeneousZero c ∩ (actualProjectiveNormalAdaptedChart c hc i).source) =
      {z : V (d+1) | z 0 = 0} := by
  rw [← actualProjectiveLinearHyperplane_range c hc,← actualProjectiveCoordinateHyperplane_ambient_chart_range i]
  ext z
  constructor
  · rintro ⟨_,⟨⟨q,rfl⟩,hq⟩,rfl⟩
    let p := actualProjectiveCoordinateHyperplane d q
    refine ⟨p,⟨⟨q,rfl⟩,(actualProjectiveNormalAdaptedChart_source c hc i p).mp hq⟩,?_⟩
    exact (actualProjectiveNormalAdaptedChart_map c hc i p).symm
  · rintro ⟨_,⟨⟨q,rfl⟩,hq⟩,rfl⟩
    let p := actualProjectiveCoordinateHyperplane d q
    refine ⟨actualProjectiveLinearHyperplaneInclusion c hc q,
      ⟨⟨q,rfl⟩,(actualProjectiveNormalAdaptedChart_source c hc i p).mpr hq⟩,?_⟩
    exact actualProjectiveNormalAdaptedChart_map c hc i p

theorem actualProjectiveNormalAdaptedChart_analytic
    (c : V (d+1+1)) (hc : c ≠ 0) (i : Fin (d+1)) :
    ContMDiffOn (IC (d+1)) (IC (d+1)) ω (actualProjectiveNormalAdaptedChart c hc i)
      (actualProjectiveNormalAdaptedChart c hc i).source := by
  have hh : ordinaryStdChart i.succ ∈ maximalAtlas (IC (d+1)) ω (Q (d+1)) :=
    subset_maximalAtlas (mem_range_self i.succ)
  exact (contMDiffOn_of_mem_maximalAtlas hh).comp
    (actualProjectiveLinearMap_analytic (actualNormalUnitary c hc).symm).contMDiffOn (fun _ hs => hs)

#print axioms actualNormalUnitary_preserves
#print axioms actualNormalUnitary_zeroPosition
#print axioms actualProjectiveHomogeneousZero_mk
#print axioms actualProjectiveLinearHyperplane_preimage
#print axioms actualProjectiveLinearHyperplane_range
#print axioms actualProjectiveLinearHyperplane_isClosedEmbedding
#print axioms actualProjectiveLinearHyperplane_analytic
#print axioms actualProjectiveNormalAdaptedChart_hyperplane
#print axioms actualProjectiveNormalAdaptedChart_analytic
end CannasHarness.Ch16ProjectiveLinearHyperplane
