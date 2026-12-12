import CannasHarness.Chapter21ActualHW16UnitaryTraceComparison
import CannasHarness.Chapter21ActualHW16HermitianOrbitSlice

/-! The actual canonical trace form on a genuine Hermitian conjugacy
class, with compatible smooth closed ambient extensions in every verified
orbit chart. This uses the constructed smooth unitary lifts. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Matrix Matrix.Norms.Operator Topology
open Filter
namespace CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "U" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
local instance : ContinuousSMul ℝ H :=
  inferInstanceAs (ContinuousSMul ℝ (selfAdjoint.submodule ℝ M))

/-- An actual smooth lift of the conjugacy class has the prescribed right
matrix velocity in the skew-Hermitian Lie algebra, and the velocity in the
orbit is the actual commutator at the moved point. -/
theorem hw16ActualLift_tangent_velocity (ξ η : H) {S : Set H} (A : H → U)
    (hS : IsOpen S) (hη : η ∈ S) (hηO : η ∈ MulAction.orbit U ξ)
    (hA : DifferentiableAt ℝ (fun z => (A z : M)) η)
    (hLift : ∀ z ∈ S, z ∈ MulAction.orbit U ξ → A z • ξ = z)
    (v : hw16LiftableOrbitVelocities η) :
    let V := fderiv ℝ (fun z => (A z : M)) η (v:H)
    ∃ X : skewAdjoint M,
      (X:M) = V*star (A η:M) ∧ hw16VelocityToRange η X = v ∧
      star V = -(star (A η:M)*V*star (A η:M)) := by
  let V := fderiv ℝ (fun z => (A z : M)) η (v:H)
  obtain ⟨c,h0,hc,ho⟩ := (hw16ActualHermitianOrbit_tangent_velocity_iff η (v:H)).1 v.property
  let B : ℝ → U := fun t => A (c t)
  have hB : HasDerivAt (fun t : ℝ => (B t : M)) V 0 :=
    hA.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc h0.symm
  have h0B : B 0 = A η := congrArg A h0
  have hV : star V = -(star (A η:M)*V*star (A η:M)) := by
    have h := hw16UnitaryCurve_velocity_adjoint B hB
    rw [h0B] at h
    exact h
  let X : skewAdjoint M := ⟨V*star (A η:M),skewAdjoint.mem_iff.mpr
    ((Matrix.star_eq_conjTranspose _).trans (hw16Unitary_rightVelocity_skew (A η) V hV))⟩
  have hOrb : MulAction.orbit U η = MulAction.orbit U ξ := MulAction.orbit_eq_iff.mpr hηO
  have hx : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), c t ∈ S := by
    apply hc.continuousAt
    rw [h0]
    exact hS.mem_nhds hη
  have he : (fun t : ℝ => ((B t • ξ : H):M)) =ᶠ[𝓝 (0:ℝ)] fun t => (c t:M) := by
    filter_upwards [hx,ho] with t ht hto
    have hto' : c t ∈ MulAction.orbit U ξ := hOrb ▸ hto
    exact congrArg Subtype.val (hLift (c t) ht hto')
  have hp := (hw16UnitaryCurve_conjugation_hasDerivAt ξ B hB).congr_of_eventuallyEq he.symm
  rw [h0B,hLift η hη hηO] at hp
  have hv := (selfAdjoint.submodule ℝ M).subtypeL.hasFDerivAt.comp_hasDerivAt 0 hc
  change HasDerivAt (fun t : ℝ => (c t:M)) ((v:H):M) 0 at hv
  have hh := hp.unique hv
  exact ⟨X,rfl,Subtype.ext (Subtype.ext hh),hV⟩

theorem hw16ActualLift_dTrace_isOrbitTwoForm (ξ η : H) {S : Set H} (A : H → U)
    (hS : IsOpen S) (hη : η ∈ S) (hηO : η ∈ MulAction.orbit U ξ)
    (hA : ContDiffOn ℝ ∞ (fun z => (A z : M)) S)
    (hLift : ∀ z ∈ S, z ∈ MulAction.orbit U ξ → A z • ξ = z)
    (v w : hw16LiftableOrbitVelocities η) :
    extDeriv (hw16TraceLiftPotential ξ (fun z => (A z:M))) η ![(v:H),(w:H)] =
      hw16OrbitVelocityForm η v w := by
  let B : H → M := fun z => A z
  have hAt : ContDiffAt ℝ ∞ B η := hA.contDiffAt (hS.mem_nhds hη)
  let V := fderiv ℝ B η (v:H)
  let W := fderiv ℝ B η (w:H)
  obtain ⟨X,hX,hv,hV⟩ := hw16ActualLift_tangent_velocity ξ η A hS hη hηO
    (hAt.differentiableAt (by simp)) hLift v
  obtain ⟨Y,hY,hw,hW⟩ := hw16ActualLift_tangent_velocity ξ η A hS hη hηO
    (hAt.differentiableAt (by simp)) hLift w
  rw [hw16TraceLiftPotential_d_apply ξ hAt]
  have h := hw16TracePrimitive_unitary_compare ξ (A η) V W hV hW
  rw [hLift η hη hηO,←hX,←hY] at h
  have hVW : hw16OrbitVelocityForm η v w = hw16OmegaRealForm (η:M) (X:M) (Y:M) := by
    calc
      hw16OrbitVelocityForm η v w =
          hw16OrbitVelocityForm η (hw16VelocityToRange η X) (hw16VelocityToRange η Y) :=
        by rw [hv,hw]
      _ = _ := hw16OrbitVelocityForm_pullback η X Y
  change -(Complex.I * Matrix.trace ((ξ:M)*(star V*W-star W*V))).re = _
  exact h.trans hVW.symm

/-- A valid embedded orbit chart, its actual smooth unitary lift of the
fixed base, and the actual closed ambient extension of the signed orbit
two-form by the trace potential. -/
structure Hw16OrbitClosedFormPatch (ξ η : H) where
  slice : Hw16ActualHermitianOrbitSlice η
  lift : H → U
  lift_smooth : ContDiffOn ℝ ∞ (fun z => (lift z:M)) slice.chart.target
  straightens_fixed : ∀ z ∈ slice.chart.target,
    z ∈ MulAction.orbit U ξ ↔ (slice.chart.symm z).2 = 0
  lift_represents : ∀ z ∈ slice.chart.target, z ∈ MulAction.orbit U ξ → lift z • ξ = z
  primitive_smooth : ContDiffOn ℝ ∞ (hw16TraceLiftPotential ξ (fun z => (lift z:M))) slice.chart.target
  local_twoForm_smooth : ContDiffOn ℝ ∞
    (extDeriv (hw16TraceLiftPotential ξ (fun z => (lift z:M)))) slice.chart.target
  local_twoForm_closed : ∀ z ∈ slice.chart.target,
    extDeriv (extDeriv (hw16TraceLiftPotential ξ (fun w => (lift w:M)))) z = 0
  local_twoForm_eq : ∀ z ∈ slice.chart.target, z ∈ MulAction.orbit U ξ →
    ∀ v w : hw16LiftableOrbitVelocities z,
      extDeriv (hw16TraceLiftPotential ξ (fun y => (lift y:M))) z ![(v:H),(w:H)] =
        hw16OrbitVelocityForm z v w

theorem homework16_3_actual_orbit_locally_exact (ξ η : H) (hη : η ∈ MulAction.orbit U ξ) :
    Nonempty (Hw16OrbitClosedFormPatch ξ η) := by
  obtain ⟨S,A,hS,hO,hA⟩ := hw16ActualHermitianOrbit_slice_at_member ξ η hη
  have ho := S.chart.open_target
  exact ⟨⟨S,A,hS,hO,hA,hw16TraceLiftPotential_smooth ξ ho hS,
    hw16TraceLiftPotential_d_smooth ξ ho hS,
    hw16TraceLiftPotential_d_closed ξ ho hS,
    fun z hz hOz => hw16ActualLift_dTrace_isOrbitTwoForm ξ z A ho hz hOz hS hA⟩⟩

/-- No choice of lift or of an ambient extension affects either tangent
argument of the actual two-form on overlaps of true orbit charts. -/
theorem hw16OrbitClosedFormPatch_agrees_on_overlap (ξ η η' : H)
    (P : Hw16OrbitClosedFormPatch ξ η) (P' : Hw16OrbitClosedFormPatch ξ η')
    (z : H) (hz : z ∈ MulAction.orbit U ξ)
    (hP : z ∈ P.slice.chart.target) (hP' : z ∈ P'.slice.chart.target)
    (v w : hw16LiftableOrbitVelocities z) :
    extDeriv (hw16TraceLiftPotential ξ (fun y => (P.lift y:M))) z ![(v:H),(w:H)] =
      extDeriv (hw16TraceLiftPotential ξ (fun y => (P'.lift y:M))) z ![(v:H),(w:H)] :=
  (P.local_twoForm_eq z hP hz v w).trans (P'.local_twoForm_eq z hP' hz v w).symm

/-- A single pointwise bilinear tensor on the actual orbit subtype.
The verified local exact representatives are compatible on all overlaps. -/
def hw16ActualHermitianOrbitTwoForm (ξ : H) (η : MulAction.orbit U ξ) :
    LinearMap.BilinForm ℝ (hw16LiftableOrbitVelocities (η:H)) :=
  hw16OrbitVelocityForm (η:H)

theorem homework16_3_actual_compact_orbit_has_compatible_closed_forms (ξ : H) :
    IsCompact (MulAction.orbit U ξ) ∧ ∀ η : MulAction.orbit U ξ,
      (hw16ActualHermitianOrbitTwoForm ξ η).IsAlt ∧
      (hw16ActualHermitianOrbitTwoForm ξ η).Nondegenerate ∧
      Nonempty (Hw16OrbitClosedFormPatch ξ (η:H)) :=
  ⟨hw16ActualHermitianOrbit_compact ξ,fun η =>
    ⟨hw16OrbitVelocityForm_alternating (η:H),hw16OrbitVelocityForm_nondegenerate (η:H),
      homework16_3_actual_orbit_locally_exact ξ (η:H) η.property⟩⟩

#print axioms hw16ActualLift_tangent_velocity
#print axioms hw16ActualLift_dTrace_isOrbitTwoForm
#print axioms homework16_3_actual_orbit_locally_exact
#print axioms hw16OrbitClosedFormPatch_agrees_on_overlap
#print axioms homework16_3_actual_compact_orbit_has_compatible_closed_forms
end CannasHarness.Smooth.Ch21HW16
