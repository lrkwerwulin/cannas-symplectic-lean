import CannasHarness.Chapter17ActualFlatComplexTorusCompactTopology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Quotient

/-! Give the literal marked torus its Euclidean, not sup-norm, quotient metric.
The metric is pulled back on the same original carrier through the change of
norm coordinates, with exactly the existing original quotient topology. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Topology

namespace CannasHarness.Ch17ActualFlatComplexTorus

abbrev FlatTorusHilbert (n : ℕ) := EuclideanSpace ℂ (Fin n)

def flatTorusHilbertReadout (n : ℕ) : FlatTorusHilbert n ≃L[ℝ] FlatTorusComplexPlane n :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)

variable {n : ℕ}

def flatTorusHilbertPeriods (L : FlatTorusMark n) : AddSubgroup (FlatTorusHilbert n) :=
  (flatTorusLattice L).comap (flatTorusHilbertReadout n).toLinearEquiv.toAddEquiv.toAddMonoidHom

theorem flatTorusHilbertPeriods_mem (L : FlatTorusMark n) (z : FlatTorusHilbert n) :
    z ∈ flatTorusHilbertPeriods L ↔ flatTorusHilbertReadout n z ∈ flatTorusLattice L := Iff.rfl

theorem flatTorusHilbertPeriods_closed (L : FlatTorusMark n) :
    IsClosed (flatTorusHilbertPeriods L : Set (FlatTorusHilbert n)) := by
  change IsClosed ((flatTorusCoordinateHom L ∘ flatTorusHilbertReadout n) ⁻¹' {0})
  exact isClosed_singleton.preimage ((flatTorusCoordinateHom_open_quotient L).continuous.comp
    (flatTorusHilbertReadout n).continuous)

local instance (L : FlatTorusMark n) :
    IsClosed (flatTorusHilbertPeriods L : Set (FlatTorusHilbert n)) :=
  flatTorusHilbertPeriods_closed L

abbrev FlatTorusHilbertQuotient (L : FlatTorusMark n) :=
  FlatTorusHilbert n ⧸ flatTorusHilbertPeriods L

def flatTorusHilbertProjection (L : FlatTorusMark n) :
    FlatTorusHilbert n →+ FlatTorusHilbertQuotient L :=
  QuotientAddGroup.mk' (flatTorusHilbertPeriods L)

def flatTorusHilbertModel (L : FlatTorusMark n) :
    ActualFlatComplexTorus L ≃+ FlatTorusHilbertQuotient L := by
  apply QuotientAddGroup.congr (flatTorusLattice L) (flatTorusHilbertPeriods L)
    (flatTorusHilbertReadout n).symm.toLinearEquiv.toAddEquiv
  ext z
  change (∃ x ∈ flatTorusLattice L, (flatTorusHilbertReadout n).symm x = z) ↔
    flatTorusHilbertReadout n z ∈ flatTorusLattice L
  constructor
  · rintro ⟨x,hx,rfl⟩
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  · intro hz
    exact ⟨flatTorusHilbertReadout n z,hz,(flatTorusHilbertReadout n).symm_apply_apply z⟩

theorem flatTorusHilbertModel_projection (L : FlatTorusMark n) (z : FlatTorusComplexPlane n) :
    flatTorusHilbertModel L (flatTorusProjection L z) =
      flatTorusHilbertProjection L ((flatTorusHilbertReadout n).symm z) := rfl

theorem flatTorusHilbertModel_inverse_projection (L : FlatTorusMark n) (z : FlatTorusHilbert n) :
    (flatTorusHilbertModel L).symm (flatTorusHilbertProjection L z) =
      flatTorusProjection L (flatTorusHilbertReadout n z) := by
  apply (flatTorusHilbertModel L).injective
  rw [AddEquiv.apply_symm_apply, flatTorusHilbertModel_projection,
    ContinuousLinearEquiv.symm_apply_apply]

def flatTorusHilbertHomeomorph (L : FlatTorusMark n) :
    ActualFlatComplexTorus L ≃ₜ FlatTorusHilbertQuotient L where
  toEquiv := (flatTorusHilbertModel L).toEquiv
  continuous_toFun := by
    change Continuous (flatTorusHilbertModel L)
    rw [← (flatTorusProjection_open_quotient L).continuous_comp_iff]
    have h : Continuous (flatTorusHilbertProjection L) := QuotientAddGroup.continuous_mk
    exact h.comp (flatTorusHilbertReadout n).symm.continuous
  continuous_invFun := by
    change Continuous (flatTorusHilbertModel L).symm
    have hq : IsOpenQuotientMap (flatTorusHilbertProjection L) :=
      QuotientAddGroup.isOpenQuotientMap_mk
    rw [← hq.continuous_comp_iff]
    have h : ((flatTorusHilbertModel L).symm ∘ flatTorusHilbertProjection L) =
        flatTorusProjection L ∘ flatTorusHilbertReadout n :=
      funext (flatTorusHilbertModel_inverse_projection L)
    rw [h]
    exact (flatTorusProjection_open_quotient L).continuous.comp
      (flatTorusHilbertReadout n).continuous

@[implicit_reducible]
def flatTorusQuotientMetric (L : FlatTorusMark n) : MetricSpace (ActualFlatComplexTorus L) :=
  (flatTorusHilbertHomeomorph L).isEmbedding.comapMetricSpace (flatTorusHilbertHomeomorph L)

theorem flatTorusQuotientMetric_topology (L : FlatTorusMark n) :
    (flatTorusQuotientMetric L).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ActualFlatComplexTorus L)) := rfl

/-- Explicitly select the new ℓ² quotient metric, not the Pi sup quotient default. -/
def flatTorusQuotientDist (L : FlatTorusMark n) : ActualFlatComplexTorus L → ActualFlatComplexTorus L → ℝ :=
  @dist _ (flatTorusQuotientMetric L).toDist

def flatTorusQuotientBall (L : FlatTorusMark n) (p : ActualFlatComplexTorus L) (r : ℝ) :
    Set (ActualFlatComplexTorus L) :=
  @Metric.ball _ (flatTorusQuotientMetric L).toPseudoMetricSpace p r

theorem flatTorusQuotientBall_open (L : FlatTorusMark n) (p : ActualFlatComplexTorus L) (r : ℝ) :
    IsOpen (flatTorusQuotientBall L p r) :=
  @Metric.isOpen_ball _ (flatTorusQuotientMetric L).toPseudoMetricSpace p r

theorem flatTorusQuotientMetric_distance (L : FlatTorusMark n) (p q : ActualFlatComplexTorus L) :
    flatTorusQuotientDist L p q = dist (flatTorusHilbertModel L p) (flatTorusHilbertModel L q) := rfl

theorem flatTorusQuotientMetric_original_translate_inf (L : FlatTorusMark n)
    (x y : FlatTorusComplexPlane n) :
    flatTorusQuotientDist L (flatTorusProjection L x) (flatTorusProjection L y) =
      sInf ((fun s : FlatTorusHilbert n => ‖(flatTorusHilbertReadout n).symm (x-y)+s‖) ''
        (flatTorusHilbertPeriods L : Set (FlatTorusHilbert n))) := by
  rw [flatTorusQuotientMetric_distance,flatTorusHilbertModel_projection,
    flatTorusHilbertModel_projection,dist_eq_norm,← map_sub,← map_sub]
  exact quotient_norm_mk_eq (flatTorusHilbertPeriods L) _

#print axioms flatTorusHilbertPeriods_closed
#print axioms flatTorusHilbertModel_projection
#print axioms flatTorusHilbertModel_inverse_projection
#print axioms flatTorusHilbertHomeomorph
#print axioms flatTorusQuotientMetric_topology
#print axioms flatTorusQuotientBall_open
#print axioms flatTorusQuotientMetric_distance
#print axioms flatTorusQuotientMetric_original_translate_inf

end CannasHarness.Ch17ActualFlatComplexTorus
