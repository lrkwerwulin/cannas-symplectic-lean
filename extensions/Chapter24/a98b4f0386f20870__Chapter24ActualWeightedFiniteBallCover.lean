import CannasHarness.Chapter24ActualWeightedCompactLevel
import CannasHarness.Chapter24ActualWeightedStabilizerChart

/-! Cannas da Silva §24.5. The literal finite point-stabilizer ball
charts cover the native weighted projective quotient, not merely the
larger affine finite-group coordinate patches. Compactness gives a
finite subcover that works on both original models. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 275000

noncomputable section
open Set Function Topology

namespace CannasHarness.Chapter24ActualWeightedFiniteBallCover

open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24WeightedFiniteCoordinateChart Chapter24ActualWeightedResidualBall
  Chapter24ActualWeightedStabilizerChart Chapter24ActualWeightedCompactLevel

variable {n : ℕ}

/-- An actual old-style affine ball, equipped with the literal pivot,
positive weight, ball radius and genuine residual separation. -/
structure ActualWeightedBallChartData (w : Fin n → ℕ) where
  pivot : Fin n
  weight_pos : 0 < w pivot
  center : Transverse pivot
  radius : ℝ
  radius_pos : 0 < radius
  separates : ActualWeightedResidualBallSeparates w pivot center radius

variable {w : Fin n → ℕ}

abbrev ActualWeightedBallChartData.model (c : ActualWeightedBallChartData w) :=
  ActualWeightedStabilizerBall c.pivot c.center c.radius

abbrev ActualWeightedBallChartData.quotient (c : ActualWeightedBallChartData w) :=
  ActualWeightedStabilizerBallQuotient w c.pivot c.weight_pos c.center c.radius

def ActualWeightedBallChartData.projectiveChart (c : ActualWeightedBallChartData w) :
    c.quotient → ComplexProjectiveQuotient w :=
  actualWeightedStabilizerBallChart w c.pivot c.weight_pos c.center c.radius c.separates

theorem ActualWeightedBallChartData.projectiveChart_openEmbedding (c : ActualWeightedBallChartData w) :
    IsOpenEmbedding c.projectiveChart :=
  actualWeightedStabilizerBallChart_openEmbedding w c.pivot c.weight_pos c.center c.radius c.separates

def ActualWeightedBallChartData.circleChart (c : ActualWeightedBallChartData w)
    (hw : ∀ k, 0 < w k) (ξ : ℝ) (hξ : ξ < 0) : c.quotient → CircleReducedQuotient w ξ :=
  weightedProjectivization_homeomorph_original_circle_reduction w hw ξ hξ ∘ c.projectiveChart

theorem ActualWeightedBallChartData.circleChart_openEmbedding (c : ActualWeightedBallChartData w)
    (hw : ∀ k, 0 < w k) (ξ : ℝ) (hξ : ξ < 0) : IsOpenEmbedding (c.circleChart hw ξ hξ) :=
  (weightedProjectivization_homeomorph_original_circle_reduction w hw ξ hξ).isOpenEmbedding.comp
    c.projectiveChart_openEmbedding

theorem ActualWeightedBallChartData.circleChart_mk (c : ActualWeightedBallChartData w)
    (hw : ∀ k, 0 < w k) (ξ : ℝ) (hξ : ξ < 0) (a : c.model) :
    c.circleChart hw ξ hξ
      (actualWeightedStabilizerBallMk w c.pivot c.weight_pos c.center c.radius a) =
        circleQuotientMk w ξ (normalizeToLevel w hw ξ hξ (sliceVector c.pivot a.val)) := rfl

theorem actualWeightedBallChartData_covers (w : Fin n → ℕ) (hw : ∀ k, 0 < w k) :
    (⋃ c : ActualWeightedBallChartData w, range c.projectiveChart) = univ := by
  refine eq_univ_of_forall fun p => ?_
  have hp : p ∈ ⋃ i : Fin n, coordinatePatch w i := by
    rw [coordinatePatches_cover]
    exact mem_univ p
  obtain ⟨i,hi⟩ := mem_iUnion.mp hp
  let p' : coordinatePatch w i := ⟨p,hi⟩
  let e := weightedCoordinateChart w i (hw i)
  obtain ⟨v,hv⟩ := Quotient.exists_rep (e.symm p')
  have hv' : residualMk w i v = e.symm p' := hv
  have hq : e (residualMk w i v) = p' :=
    (congrArg e hv').trans (e.apply_symm_apply p')
  have hvp : complexQuotientMk w (sliceVector i v) = p := congrArg Subtype.val hq
  obtain ⟨r,hr,hsep⟩ := actualWeightedResidualBall_exists w i (hw i) v
  let c : ActualWeightedBallChartData w := ⟨i,hw i,v,r,hr,hsep⟩
  let a : c.model := ⟨v,Metric.mem_ball_self hr⟩
  exact mem_iUnion.mpr ⟨c,actualWeightedStabilizerBallMk w i (hw i) v r a,hvp⟩

/-- A single genuinely finite family of point-stabilizer charts covers
both original quotient spaces; the circle charts apply the exact
native normalization on every representative. -/
theorem actualWeightedBallChartData_finite_covers (w : Fin n → ℕ) (hw : ∀ k, 0 < w k)
    (ξ : ℝ) (hξ : ξ < 0) :
    ∃ F : Finset (ActualWeightedBallChartData w),
      (⋃ c ∈ F, range c.projectiveChart) = univ ∧
      (⋃ c ∈ F, range (c.circleChart hw ξ hξ)) = univ := by
  letI : CompactSpace (ComplexProjectiveQuotient w) := actualWeightedProjectiveQuotient_compactSpace w hw ξ hξ
  have hc : (univ : Set (ComplexProjectiveQuotient w)) ⊆
      ⋃ c : ActualWeightedBallChartData w, range c.projectiveChart := by
    rw [actualWeightedBallChartData_covers w hw]
  obtain ⟨F,hF⟩ := isCompact_univ.elim_finite_subcover
    (fun c : ActualWeightedBallChartData w => range c.projectiveChart)
    (fun c => c.projectiveChart_openEmbedding.isOpen_range) hc
  refine ⟨F,subset_antisymm (subset_univ _) hF,eq_univ_of_forall ?_⟩
  intro p
  let e := weightedProjectivization_homeomorph_original_circle_reduction w hw ξ hξ
  have h : e.symm p ∈ ⋃ c ∈ F, range c.projectiveChart := hF (mem_univ _)
  obtain ⟨c,hc⟩ := mem_iUnion.mp h
  obtain ⟨hcF,a,ha⟩ := mem_iUnion.mp hc
  have ha' : c.circleChart hw ξ hξ a = p :=
    (congrArg e ha).trans (e.apply_symm_apply p)
  exact mem_iUnion.mpr ⟨c,mem_iUnion.mpr ⟨hcF,a,ha'⟩⟩

#print axioms ActualWeightedBallChartData.projectiveChart_openEmbedding
#print axioms ActualWeightedBallChartData.circleChart_openEmbedding
#print axioms ActualWeightedBallChartData.circleChart_mk
#print axioms actualWeightedBallChartData_covers
#print axioms actualWeightedBallChartData_finite_covers

end CannasHarness.Chapter24ActualWeightedFiniteBallCover
