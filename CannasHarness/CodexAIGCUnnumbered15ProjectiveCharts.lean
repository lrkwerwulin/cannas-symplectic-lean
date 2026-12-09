import CannasHarness.CodexAIGCUnnumbered16ProjectiveOverlap
import Mathlib.LinearAlgebra.Projectivization.Basic

/-! Homework 11 item 1, PDF97:b002–b006. Exact affine normalization
charts on Mathlib's homogeneous scalar-orbit quotient. -/

set_option autoImplicit false
noncomputable section
open Set Topology
open scoped LinearAlgebra.Projectivization ContDiff Manifold

namespace CannasHarness.Smooth.Ch15ProjectiveCharts

open Ch16ProjectiveOverlap

abbrev Homogeneous (n : ℕ) := Fin (n+1) → ℂ
abbrev CP (n : ℕ) := ℙ ℂ (Homogeneous n)

variable {n : ℕ}

/-- Precisely those homogeneous orbits with nonzero i-th coordinate. -/
def affineDomain (i : Fin (n+1)) : Set (CP n) :=
  {p | p.rep i ≠ 0}

@[simp] theorem mk_mem_affineDomain (i : Fin (n+1))
    (v : Homogeneous n) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ affineDomain i ↔ v i ≠ 0 := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  change (Projectivization.mk ℂ v hv).rep i ≠ 0 ↔ v i ≠ 0
  rw [← ha]
  change (a : ℂ) * v i ≠ 0 ↔ v i ≠ 0
  simp [Units.ne_zero]

/-- The actual affine chart domains cover all nonzero homogeneous orbits. -/
theorem exists_mem_affineDomain (p : CP n) : ∃ i : Fin (n+1), p ∈ affineDomain i := by
  classical
  by_contra h
  apply p.rep_nonzero
  funext i
  exact not_ne_iff.mp (fun hn => h ⟨i, hn⟩)

/-- Normalize a vector by dividing by its pivot and omitting that slot. -/
def affineRatios (i : Fin (n+1)) (v : Homogeneous n) : Ch15Chart n :=
  WithLp.toLp 2 fun j : Fin n => v (i.succAbove j) / v i

@[simp] theorem affineRatios_apply (i : Fin (n+1)) (v : Homogeneous n) (j : Fin n) :
    affineRatios i v j = v (i.succAbove j) / v i := rfl

private theorem affineRatios_scale (i : Fin (n+1)) (v : Homogeneous n)
    (a : ℂ) (ha : a ≠ 0) :
    affineRatios i (a • v) = affineRatios i v := by
  ext j
  simp only [affineRatios_apply, Pi.smul_apply, smul_eq_mul]
  exact mul_div_mul_left _ _ ha

/-- The normalization formula descends to the actual projective quotient.
Off the chart domain, its total extension is irrelevant. -/
def affineCoordinates (i : Fin (n+1)) : CP n → Ch15Chart n :=
  Projectivization.lift (fun v => affineRatios i v.val) (fun a b t h => by
    have ht : t ≠ 0 := by
      intro hz
      exact a.property (by simpa [hz] using h)
    change affineRatios i (a : Homogeneous n) = affineRatios i (b : Homogeneous n)
    rw [h]
    exact affineRatios_scale i b.val t ht)

@[simp] theorem affineCoordinates_mk (i : Fin (n+1)) (v : Homogeneous n) (hv : v ≠ 0) :
    affineCoordinates i (Projectivization.mk ℂ v hv) = affineRatios i v := rfl

theorem affineCoordinates_rep (i : Fin (n+1)) (p : CP n) :
    affineCoordinates i p = affineRatios i p.rep := by
  conv_lhs => rw [← p.mk_rep]
  rfl

/-- Insert a homogeneous coordinate 1 in the given pivot position. -/
def homogeneousRepresentative (i : Fin (n+1)) (z : Ch15Chart n) : Homogeneous n :=
  i.insertNth (1 : ℂ) (fun j => z j)

@[simp] theorem homogeneousRepresentative_pivot (i : Fin (n+1)) (z : Ch15Chart n) :
    homogeneousRepresentative i z i = 1 := by
  simp [homogeneousRepresentative]

@[simp] theorem homogeneousRepresentative_succAbove (i : Fin (n+1)) (z : Ch15Chart n)
    (j : Fin n) : homogeneousRepresentative i z (i.succAbove j) = z j := by
  simp [homogeneousRepresentative]

theorem homogeneousRepresentative_nonzero (i : Fin (n+1)) (z : Ch15Chart n) :
    homogeneousRepresentative i z ≠ 0 := by
  intro h
  have hi := congrFun h i
  simp at hi

/-- The inverse affine chart sends z to the orbit of its normalized
homogeneous representative. -/
def fromAffine (i : Fin (n+1)) (z : Ch15Chart n) : CP n :=
  Projectivization.mk ℂ (homogeneousRepresentative i z) (homogeneousRepresentative_nonzero i z)

theorem fromAffine_mem (i : Fin (n+1)) (z : Ch15Chart n) :
    fromAffine i z ∈ affineDomain i := by
  simp [fromAffine]

theorem affineCoordinates_fromAffine (i : Fin (n+1)) (z : Ch15Chart n) :
    affineCoordinates i (fromAffine i z) = z := by
  ext j
  simp [fromAffine]

private theorem fromAffine_affineRatios (i : Fin (n+1))
    (v : Homogeneous n) (hv : v ≠ 0) (hi : v i ≠ 0) :
    fromAffine i (affineRatios i v) = Projectivization.mk ℂ v hv := by
  unfold fromAffine
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  refine ⟨(v i)⁻¹, ?_⟩
  funext j
  refine i.succAboveCases ?_ (fun k => ?_) j
  · change (v i)⁻¹ * v i = homogeneousRepresentative i (affineRatios i v) i
    rw [homogeneousRepresentative_pivot, inv_mul_cancel₀ hi]
  · change (v i)⁻¹ * v (i.succAbove k) =
      homogeneousRepresentative i (affineRatios i v) (i.succAbove k)
    rw [homogeneousRepresentative_succAbove, affineRatios_apply, div_eq_mul_inv]
    exact mul_comm _ _

theorem fromAffine_affineCoordinates (i : Fin (n+1)) (p : CP n) (hp : p ∈ affineDomain i) :
    fromAffine i (affineCoordinates i p) = p := by
  rw [affineCoordinates_rep]
  exact (fromAffine_affineRatios i p.rep p.rep_nonzero hp).trans p.mk_rep

/-- The actual affine CP domain is in bijection with the complex model space. -/
def affineEquiv (i : Fin (n+1)) : affineDomain i ≃ Ch15Chart n where
  toFun p := affineCoordinates i p
  invFun z := ⟨fromAffine i z, fromAffine_mem i z⟩
  left_inv p := Subtype.ext (fromAffine_affineCoordinates i p p.property)
  right_inv := affineCoordinates_fromAffine i

/-- Chart-transition source, defined in terms of the actual quotient chart. -/
def transitionDomain (i j : Fin (n+1)) : Set (Ch15Chart n) :=
  {z | fromAffine i z ∈ affineDomain j}

@[simp] theorem mem_transitionDomain (i j : Fin (n+1)) (z : Ch15Chart n) :
    z ∈ transitionDomain i j ↔ homogeneousRepresentative i z j ≠ 0 := by
  exact mk_mem_affineDomain j _ _

/-- Coordinate transition between literal affine normalization charts. -/
def transition (i j : Fin (n+1)) (z : Ch15Chart n) : Ch15Chart n :=
  affineCoordinates j (fromAffine i z)

@[simp] theorem transition_apply (i j : Fin (n+1)) (z : Ch15Chart n) (a : Fin n) :
    transition i j z a =
      homogeneousRepresentative i z (j.succAbove a) / homogeneousRepresentative i z j := rfl

/-- The named 0-to-1 chart overlap is exactly the existing V41 domain. -/
theorem transitionDomain_zero_one (m : ℕ) :
    transitionDomain (0 : Fin (m+2)) (1 : Fin (m+2)) = overlap m := by
  ext z
  rw [mem_transitionDomain]
  change homogeneousRepresentative (0 : Fin (m+2)) z (Fin.succ (0 : Fin (m+1))) ≠ 0 ↔ z 0 ≠ 0
  rw [← Fin.zero_succAbove, homogeneousRepresentative_succAbove]

/-- The actual named quotient transition is literally the reciprocal
coordinate change of Homework 11 and V41. -/
theorem transition_zero_one (z : AffineChart n) :
    transition (0 : Fin (n+2)) (1 : Fin (n+2)) z = reciprocalTransition z := by
  have hp : homogeneousRepresentative (0 : Fin (n+2)) z 1 = z 0 := by
    change homogeneousRepresentative (0 : Fin (n+2)) z (Fin.succ (0 : Fin (n+1))) = z 0
    rw [← Fin.zero_succAbove, homogeneousRepresentative_succAbove]
  ext j
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [transition_apply, Fin.one_succAbove_zero, homogeneousRepresentative_pivot, hp,
      reciprocalTransition_zero, one_div]
  · rw [transition_apply, Fin.one_succAbove_succ, hp, reciprocalTransition_succ]
    rw [← Fin.zero_succAbove, homogeneousRepresentative_succAbove]

#print axioms mk_mem_affineDomain
#print axioms exists_mem_affineDomain
#print axioms affineEquiv
#print axioms transitionDomain_zero_one
#print axioms transition_zero_one


/-- Actual quotient topology induced by the homogeneous orbit map. -/
instance projectiveTopology (n : ℕ) : TopologicalSpace (CP n) :=
  TopologicalSpace.coinduced
    (Projectivization.mk' ℂ : {v : Homogeneous n // v ≠ 0} → CP n) inferInstance

theorem homogeneous_isQuotientMap (n : ℕ) :
    IsQuotientMap (Projectivization.mk' ℂ : {v : Homogeneous n // v ≠ 0} → CP n) :=
  ⟨⟨rfl⟩, fun p => ⟨⟨p.rep, p.rep_nonzero⟩, p.mk_rep⟩⟩

/-- The actual affine loci are open in the quotient topology. -/
theorem affineDomain_isOpen (i : Fin (n+1)) : IsOpen (affineDomain i) := by
  apply (homogeneous_isQuotientMap n).isCoinducing.isOpen_preimage.mp
  have heq : (Projectivization.mk' ℂ : {v : Homogeneous n // v ≠ 0} → CP n) ⁻¹' affineDomain i =
      {v : {v : Homogeneous n // v ≠ 0} | v.val i ≠ 0} := by
    ext v
    exact mk_mem_affineDomain i v.val v.property
  rw [heq]
  exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

theorem affineCoordinates_continuousOn (i : Fin (n+1)) :
    ContinuousOn (affineCoordinates i) (affineDomain i) := by
  rw [(homogeneous_isQuotientMap n).continuousOn_isOpen_iff (affineDomain_isOpen i)]
  change ContinuousOn (fun v : {v : Homogeneous n // v ≠ 0} => affineRatios i v.val) _
  unfold affineRatios
  apply (PiLp.continuous_toLp 2 (fun _ : Fin n => ℂ)).comp_continuousOn
  refine continuousOn_pi.mpr (fun j => ?_)
  apply (((continuous_apply (i.succAbove j)).comp continuous_subtype_val).continuousOn).div
    (((continuous_apply i).comp continuous_subtype_val).continuousOn)
  intro v hv
  exact (mk_mem_affineDomain i v.val v.property).1 hv

theorem homogeneousRepresentative_continuous (i : Fin (n+1)) :
    Continuous (homogeneousRepresentative i) := by
  refine continuous_pi (fun j => i.succAboveCases ?_ (fun k => ?_) j)
  · simpa only [homogeneousRepresentative_pivot] using
      (continuous_const : Continuous (fun _ : Ch15Chart n => (1 : ℂ)))
  · simpa only [homogeneousRepresentative_succAbove] using
      (PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) k)

theorem fromAffine_continuous (i : Fin (n+1)) : Continuous (fromAffine i) := by
  have hin : Continuous (fun z => (⟨homogeneousRepresentative i z,
      homogeneousRepresentative_nonzero i z⟩ : {v : Homogeneous n // v ≠ 0})) :=
    (homogeneousRepresentative_continuous i).subtype_mk _
  exact (homogeneous_isQuotientMap n).continuous.comp hin

/-- The normalized affine chart is literally an open partial
homeomorphism from the homogeneous quotient onto the whole model. -/
def affinePartialHomeomorph (i : Fin (n+1)) :
    OpenPartialHomeomorph (CP n) (Ch15Chart n) where
  toFun := affineCoordinates i
  invFun := fromAffine i
  source := affineDomain i
  target := univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun z _ => fromAffine_mem i z
  left_inv' := fun p hp => fromAffine_affineCoordinates i p hp
  right_inv' := fun z _ => affineCoordinates_fromAffine i z
  open_source := affineDomain_isOpen i
  open_target := isOpen_univ
  continuousOn_toFun := affineCoordinates_continuousOn i
  continuousOn_invFun := (fromAffine_continuous i).continuousOn

/-- Actual charted-space structure from the finite affine cover. -/
instance projectiveChartedSpace (n : ℕ) : ChartedSpace (Ch15Chart n) (CP n) where
  atlas := range (affinePartialHomeomorph (n := n))
  chartAt p := affinePartialHomeomorph (Classical.choose (exists_mem_affineDomain p))
  mem_chart_source p := Classical.choose_spec (exists_mem_affineDomain p)
  chart_mem_atlas p := ⟨Classical.choose (exists_mem_affineDomain p), rfl⟩

/-- All homogeneous representatives are complex-smooth in affine
coordinates, pointwise in each homogeneous coordinate. -/
theorem homogeneousRepresentative_contDiff {r : WithTop ENat}
    (i j : Fin (n+1)) :
    ContDiff ℂ r (fun z => homogeneousRepresentative i z j) := by
  refine i.succAboveCases ?_ (fun k => ?_) j
  · simpa only [homogeneousRepresentative_pivot] using
      (contDiff_const : ContDiff ℂ r (fun _ : Ch15Chart n => (1 : ℂ)))
  · simpa only [homogeneousRepresentative_succAbove] using
      (contDiff_piLp_apply (𝕜 := ℂ) (i := k) 2 :
        ContDiff ℂ r (fun z : Ch15Chart n => z k))

set_option backward.isDefEq.respectTransparency false in
/-- All actual quotient-chart transitions are complex-smooth on their
genuine overlap, in every order. The same applies in reverse order. -/
theorem transition_contDiffOn {r : WithTop ENat} (i j : Fin (n+1)) :
    ContDiffOn ℂ r (transition i j) (transitionDomain i j) := by
  refine (contDiffOn_piLp 2).2 (fun a => ?_)
  rw [show (fun z => transition i j z a) = fun z =>
    homogeneousRepresentative i z (j.succAbove a) / homogeneousRepresentative i z j from rfl]
  exact (homogeneousRepresentative_contDiff i (j.succAbove a)).contDiffOn.div
    (homogeneousRepresentative_contDiff i j).contDiffOn
    (fun z hz => (mem_transitionDomain i j z).1 hz)

private theorem chartTransition_source_eq (i j : Fin (n+1)) :
    ((affinePartialHomeomorph i).symm.trans (affinePartialHomeomorph j)).source =
      transitionDomain i j := by
  rw [OpenPartialHomeomorph.trans_source]
  change univ ∩ fromAffine i ⁻¹' affineDomain j = _
  rw [univ_inter]
  rfl

/-- The actual homogeneous orbit quotient is a complex manifold in the
pinned Mathlib IsManifold sense for precisely these affine charts. -/
instance projectiveIsComplexManifold (n : ℕ) :
    IsManifold 𝓘(ℂ, Ch15Chart n) ∞ (CP n) := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id_eq, range_id, inter_univ, chartTransition_source_eq]
  exact transition_contDiffOn i j

#print axioms homogeneous_isQuotientMap
#print axioms affineDomain_isOpen
#print axioms affinePartialHomeomorph
#print axioms transition_contDiffOn
#print axioms projectiveIsComplexManifold

end CannasHarness.Smooth.Ch15ProjectiveCharts
