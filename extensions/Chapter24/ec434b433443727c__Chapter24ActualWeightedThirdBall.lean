import CannasHarness.Chapter24ActualWeightedSamePivotOverlap

/-! Cannas da Silva §24.5: a third genuine centered separating ball
inside the actual common overlap of two arbitrary original pivot charts.
The original affine comparison gives smooth open embeddings with the
actual stabilizer monomorphisms into the two given centers. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000

noncomputable section
open Set Function Topology
open scoped ContDiff

namespace CannasHarness.Chapter24ActualWeightedThirdBall

open Chapter24WeightedFiniteCoordinateChart Chapter24ActualWeightedResidualBall
  Chapter24ActualWeightedStabilizerChart Chapter24ActualWeightedChosenPivotOverlap

variable {n : ℕ} {w : Fin n → ℕ} {i j : Fin n}
  {v : Transverse i} {u : Transverse j} {r s : ℝ} {x : Transverse i} {y : Transverse j}

/-- The third actual ball is centered at the chosen source point, with
the point stabilizer, and fits inside the genuine source of the lift. -/
structure ActualWeightedThirdBall (m : ActualWeightedChosenPivotOverlap w i j v u r s x y) where
  radius : ℝ
  positive : 0 < radius
  separates : ActualWeightedResidualBallSeparates w i x radius
  in_source : Metric.ball x radius ⊆ m.map.source

variable {m : ActualWeightedChosenPivotOverlap w i j v u r s x y}

theorem actualWeightedThirdBall_exists (hi : 0 < w i)
    (m : ActualWeightedChosenPivotOverlap w i j v u r s x y) :
    Nonempty (ActualWeightedThirdBall m) := by
  obtain ⟨a,ha,hsep⟩ := actualWeightedResidualBall_exists w i hi x
  obtain ⟨b,hb,hB⟩ := Metric.mem_nhds_iff.mp (m.map.open_source.mem_nhds m.source_point)
  have ha' : Metric.ball x (min a b) ⊆ Metric.ball x a := Metric.ball_subset_ball (min_le_left a b)
  have hb' : Metric.ball x (min a b) ⊆ Metric.ball x b := Metric.ball_subset_ball (min_le_right a b)
  refine ⟨⟨min a b,lt_min ha hb,?_,hb'.trans hB⟩⟩
  intro g c hc haC
  exact hsep g c (ha' hc) (ha' haC)

abbrev ActualWeightedThirdBall.model (d : ActualWeightedThirdBall m) :=
  ActualWeightedStabilizerBall i x d.radius

def ActualWeightedThirdBall.leftLift (d : ActualWeightedThirdBall m) :
    d.model → ActualWeightedStabilizerBall i v r :=
  fun a => ⟨a.val,m.source_ball (d.in_source a.property)⟩

def ActualWeightedThirdBall.rightLift (d : ActualWeightedThirdBall m) :
    d.model → ActualWeightedStabilizerBall j u s :=
  fun a => ⟨m.map a.val,m.target_ball (m.map.map_source (d.in_source a.property))⟩

def ActualWeightedThirdBall.leftGroup (_d : ActualWeightedThirdBall m) :
    actualWeightedAffineStabilizer w i x →* actualWeightedAffineStabilizer w i v :=
  Subgroup.inclusion m.left_stabilizer_le

def ActualWeightedThirdBall.rightGroup (_d : ActualWeightedThirdBall m) :
    actualWeightedAffineStabilizer w i x →* actualWeightedAffineStabilizer w j u :=
  (Subgroup.inclusion m.right_stabilizer_le).comp m.groupEquiv.toMonoidHom

theorem ActualWeightedThirdBall.leftGroup_injective (d : ActualWeightedThirdBall m) :
    Injective d.leftGroup :=
  Subgroup.inclusion_injective m.left_stabilizer_le

theorem ActualWeightedThirdBall.rightGroup_injective (d : ActualWeightedThirdBall m) :
    Injective d.rightGroup :=
  (Subgroup.inclusion_injective m.right_stabilizer_le).comp m.groupEquiv.injective

theorem ActualWeightedThirdBall.rightGroup_originalUnit (d : ActualWeightedThirdBall m)
    (g : actualWeightedAffineStabilizer w i x) :
    (d.rightGroup g).val.val = g.val.val :=
  m.groupEquiv_units g

theorem ActualWeightedThirdBall.leftLift_openEmbedding (d : ActualWeightedThirdBall m) :
    IsOpenEmbedding d.leftLift := by
  let p : ActualWeightedStabilizerBall i v r → Transverse i := Subtype.val
  have hp : IsOpenEmbedding p := Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  have he : IsOpenEmbedding (p ∘ d.leftLift) := Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  exact IsOpenEmbedding.of_comp d.leftLift hp he

theorem ActualWeightedThirdBall.rightLift_openEmbedding (d : ActualWeightedThirdBall m) :
    IsOpenEmbedding d.rightLift := by
  let q : d.model → m.map.source := fun a => ⟨a.val,d.in_source a.property⟩
  let p : m.map.source → Transverse i := Subtype.val
  have h₀ : IsOpenEmbedding (p ∘ q) := Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  have hq : IsOpenEmbedding q := IsOpenEmbedding.of_comp q m.map.open_source.isOpenEmbedding_subtypeVal h₀
  let P : ActualWeightedStabilizerBall j u s → Transverse j := Subtype.val
  have hP : IsOpenEmbedding P := Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  have h : IsOpenEmbedding (P ∘ d.rightLift) := m.map.isOpenEmbedding_restrict.comp hq
  exact IsOpenEmbedding.of_comp d.rightLift hP h

theorem ActualWeightedThirdBall.rightLift_smooth (d : ActualWeightedThirdBall m) :
    ContDiffOn ℂ ∞ (m.map : Transverse i → Transverse j) (Metric.ball x d.radius) ∧
      ContDiffOn ℂ ∞ (m.map.symm : Transverse j → Transverse i)
        (m.map '' Metric.ball x d.radius) ∧
      EqOn (m.map.symm ∘ m.map) id (Metric.ball x d.radius) := by
  refine ⟨m.forward_smooth.mono d.in_source,m.reverse_smooth.mono ?_,?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact m.map.map_source (d.in_source ha)
  · intro a ha
    exact m.map.left_inv (d.in_source ha)

theorem ActualWeightedThirdBall.leftLift_equivariant (d : ActualWeightedThirdBall m)
    (hi : 0 < w i) (g : actualWeightedAffineStabilizer w i x) (a : d.model) :
    d.leftLift ((actualWeightedStabilizerBallAction w i hi x d.radius).toSMul.smul g a) =
      (actualWeightedStabilizerBallAction w i hi v r).toSMul.smul (d.leftGroup g) (d.leftLift a) :=
  Subtype.ext rfl

theorem ActualWeightedThirdBall.rightLift_equivariant (d : ActualWeightedThirdBall m)
    (hi : 0 < w i) (hj : 0 < w j) (g : actualWeightedAffineStabilizer w i x) (a : d.model) :
    d.rightLift ((actualWeightedStabilizerBallAction w i hi x d.radius).toSMul.smul g a) =
      (actualWeightedStabilizerBallAction w j hj u s).toSMul.smul (d.rightGroup g) (d.rightLift a) :=
  Subtype.ext (m.equivariant_forward g a.val)

#print axioms actualWeightedThirdBall_exists
#print axioms ActualWeightedThirdBall.leftGroup_injective
#print axioms ActualWeightedThirdBall.rightGroup_injective
#print axioms ActualWeightedThirdBall.rightGroup_originalUnit
#print axioms ActualWeightedThirdBall.leftLift_openEmbedding
#print axioms ActualWeightedThirdBall.rightLift_openEmbedding
#print axioms ActualWeightedThirdBall.rightLift_smooth
#print axioms ActualWeightedThirdBall.leftLift_equivariant
#print axioms ActualWeightedThirdBall.rightLift_equivariant

end CannasHarness.Chapter24ActualWeightedThirdBall
