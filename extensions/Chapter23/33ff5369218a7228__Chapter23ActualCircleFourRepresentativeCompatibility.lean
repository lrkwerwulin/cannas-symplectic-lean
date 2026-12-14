import CannasHarness.Chapter23ActualCircleFourAdaptedOverlap
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Cannas §23.1 PDF149 b007, with the representative check explained
in §23.3 PDF153 b004. Compatibility of the *concrete* four-coordinate
formula at two representatives of one orbit. We use the given original
action and supplied adapted charts; no global descended field is built. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
noncomputable section
open Function Filter Topology Manifold
open scoped Manifold

namespace CannasHarness.Ch23CircleFourRepresentativeCompatibility
open Ch23CircleFourCoordinateReduction Ch23CircleFourNativeTangent Ch23CircleFourAdaptedOverlap

variable {E L F M G Q : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [Group G]
  [TopologicalSpace Q] [ChartedSpace F Q]
  (μ : M → ℝ) [ChartedSpace L (ZeroLevel μ)] [MulAction G (ZeroLevel μ)]

local notation "Z" => ZeroLevel μ
local notation "i" => (Subtype.val : Z → M)
local notation "IE" => 𝓘(ℝ,E)
local notation "IL" => 𝓘(ℝ,L)
local notation "IF" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

variable (q : ZeroLevel μ → Q) (p : ZeroLevel μ) (g : G)
local notation "r" => (g • p)
local notation "β" => (fun z : Z ↦ g • z)

/-- The given ambient local motion and actual level action by the same
element. These are compatibility of the original maps, not of the
candidate reduced tensors. -/
structure NativeCircleRepresentativeMotionAt
    (q₀ : ZeroLevel μ → Q) (p₀ : ZeroLevel μ) (g₀ : G)
    (h₀ : NativeAdaptedCircleFourAt (E := E) (L := L) (F := F) μ q₀ p₀)
    (k₀ : NativeAdaptedCircleFourAt (E := E) (L := L) (F := F) μ q₀ (g₀ • p₀)) where
  ambient : OpenPartialHomeomorph M M
  ambient_diff : ambient.MDifferentiable IE IE
  ambient_mem : p₀.val ∈ ambient.source
  level_diff : MDifferentiableAt IL IL (fun z : ZeroLevel μ ↦ g₀ • z) p₀
  inclusion_equal : (Subtype.val : ZeroLevel μ → M) ∘ (fun z : ZeroLevel μ ↦ g₀ • z) =ᶠ[𝓝 p₀]
    (ambient : M → M) ∘ (Subtype.val : ZeroLevel μ → M)
  projection_equal : q₀ ∘ (fun z : ZeroLevel μ ↦ g₀ • z) =ᶠ[𝓝 p₀] q₀
  moment_equal : μ ∘ (ambient : M → M) =ᶠ[𝓝 p₀.val] μ
  original_orbit_equal : (ambient : M → M) ∘ h₀.orbit =ᶠ[𝓝 (0 : ℝ)] k₀.orbit
  orbit_diff : MDifferentiableAt IR IE h₀.orbit (0 : ℝ)

variable (h : NativeAdaptedCircleFourAt (E := E) (L := L) (F := F) μ q p)
variable (k : NativeAdaptedCircleFourAt (E := E) (L := L) (F := F) μ q (g • p))

variable (m : NativeCircleRepresentativeMotionAt (E := E) (L := L) (F := F) μ q p g h k)

def ambientMotionTangent : E →L[ℝ] E := mfderiv IE IE m.ambient p.val
def levelMotionTangent (p₀ : ZeroLevel μ) (g₀ : G) : L →L[ℝ] L :=
  mfderiv IL IL (fun z : ZeroLevel μ ↦ g₀ • z) p₀
local notation "A" => ambientMotionTangent μ q p g h k m
local notation "B" => levelMotionTangent (L := L) μ p g
local notation "Xₚ" => actualOrbitVelocity μ q p h
local notation "Xᵣ" => actualOrbitVelocity μ q r k
local notation "Cₚ" => quotientChartDerivative μ q p h
local notation "Cᵣ" => quotientChartDerivative μ q r k

include m in
/-- The genuine orbit classes agree for the actual level action. -/
theorem actual_sameOrbit_class : q r = q p :=
  m.projection_equal.eq_of_nhds

private theorem actualAmbient_target : (r).val = m.ambient p.val := m.inclusion_equal.eq_of_nhds

private theorem adaptedOrbit_center {x : ZeroLevel μ}
    (d : NativeAdaptedCircleFourAt (E := E) (L := L) (F := F) μ q x) :
    d.orbit 0 = x.val := by
  have ho : d.orbit 0 = d.a (thetaLine (includeZero (d.b x)) 0) := d.orbit_eq.eq_of_nhds
  have he : x.val = d.a (includeZero (d.b x)) := d.incl_eq.eq_of_nhds
  have hz : thetaLine (includeZero (d.b x)) 0 = includeZero (d.b x) := by simp [thetaLine]
  exact ho.trans ((congrArg (d.a : V 4 → M) hz).trans he.symm)

theorem actual_motion_generator_tangent : A Xₚ = Xᵣ := by
  have he : h.orbit 0 = p.val := adaptedOrbit_center μ q h
  have ha : MDifferentiableAt IE IE (m.ambient : M → M) (h.orbit 0) :=
    he.symm ▸ m.ambient_diff.mdifferentiableAt m.ambient_mem
  have hc := mfderiv_comp (0 : ℝ) ha m.orbit_diff
  rw [he] at hc
  exact DFunLike.congr_fun
    (hc.symm.trans (m.original_orbit_equal.mfderiv_eq (I := IR) (I' := IE))) (1 : ℝ)

theorem actual_motion_moment_tangent :
    (actualMomentDerivative μ r).comp A = actualMomentDerivative μ p := by
  have he := actualAmbient_target μ q p g h k m
  have ha := m.ambient_diff.mdifferentiableAt m.ambient_mem
  have hm : MDifferentiableAt IE IR μ (m.ambient p.val) := he ▸ k.μ_diff
  have hc := mfderiv_comp p.val hm ha
  rw [← he] at hc
  exact hc.symm.trans (m.moment_equal.mfderiv_eq (I := IE) (I' := IR))

private theorem actualInclusion_diff {x : ZeroLevel μ}
    (d : NativeAdaptedCircleFourAt (E := E) (L := L) (F := F) μ q x) :
    MDifferentiableAt IL IE (Subtype.val : ZeroLevel μ → M) x := by
  have hb := d.b_smooth₁.mdifferentiableAt d.b_mem
  have hj : MDifferentiableAt 𝓘(ℝ,V 3) 𝓘(ℝ,V 4) (includeZero : V 3 → V 4) (d.b x) :=
    includeZero.mdifferentiableAt
  have ha := d.a_smooth₁.mdifferentiableAt d.a_mem
  exact (ha.comp x (hj.comp x hb)).congr_of_eventuallyEq d.incl_eq

theorem actual_motion_inclusion_tangent :
    (actualInclusionDerivative (E := E) (L := L) μ r).comp B =
      (A).comp (actualInclusionDerivative (E := E) (L := L) μ p) := by
  have hi := actualInclusion_diff μ q h
  have hj := actualInclusion_diff μ q k
  have ha := m.ambient_diff.mdifferentiableAt m.ambient_mem
  have hc := mfderiv_comp p hj m.level_diff
  have hd := mfderiv_comp p ha hi
  exact hc.symm.trans ((m.inclusion_equal.mfderiv_eq (I := IL) (I' := IE)).trans hd)

include m in
theorem actual_motion_quotient_tangent :
    (actualProjectionDerivative (L := L) (F := F) μ q r).comp B =
      actualProjectionDerivative (L := L) (F := F) μ q p := by
  have hc := mfderiv_comp p k.π_diff m.level_diff
  exact hc.symm.trans (m.projection_equal.mfderiv_eq (I := IL) (I' := IF))

variable (w : M → NativeTwo E)
def ambientMotionPreservesTensor : Prop := (w (r).val).compContinuousLinearMap A = w p.val

/-- Actual preservation and moment invariance transfer the Hamilton
equation to the other genuine orbit representative. -/
theorem actual_motion_hamilton_transport
    (inv : ambientMotionPreservesTensor μ q p g h k m w)
    (hp : NativeHamiltonAt μ q p h (w p.val)) :
    NativeHamiltonAt μ q r k (w (r).val) := by
  have hA : Surjective A := (m.ambient_diff.mfderiv_bijective m.ambient_mem).2
  intro v
  obtain ⟨u,rfl⟩ := hA v
  have hX : A Xₚ = Xᵣ := actual_motion_generator_tangent μ q p g h k m
  have hM := DFunLike.congr_fun (actual_motion_moment_tangent μ q p g h k m) u
  have hW := congrArg (fun W : NativeTwo E ↦ W ![Xₚ,u]) inv
  change (w (r).val) (fun j : Fin 2 ↦ A (![Xₚ,u] j)) = (w p.val) ![Xₚ,u] at hW
  have hV : (fun j : Fin 2 ↦ A (![Xₚ,u] j)) = ![A Xₚ,A u] :=
    funext (by intro j; fin_cases j <;> rfl)
  rw [hV,hX] at hW
  exact hW.trans ((hp u).trans hM.symm)

/-- Compatibility of the two previously defined four-coordinate
tensors, on the same actual quotient tangent model at the same class.
This is not a new globally descended tensor. -/
theorem actual_two_representative_coordinateTensors_equal
    (inv : ambientMotionPreservesTensor μ q p g h k m w)
    (hp : NativeHamiltonAt μ q p h (w p.val)) :
    actualTransverseTangentTensor μ q p h (w p.val) =
      actualTransverseTangentTensor μ q r k (w (r).val) := by
  let jₚ : L →L[ℝ] E := actualInclusionDerivative μ p
  let jᵣ : L →L[ℝ] E := actualInclusionDerivative μ r
  let qₚ : L →L[ℝ] F := actualProjectionDerivative μ q p
  let qᵣ : L →L[ℝ] F := actualProjectionDerivative μ q r
  let ηₚ := actualTransverseTangentTensor μ q p h (w p.val)
  let ηᵣ := actualTransverseTangentTensor μ q r k (w (r).val)
  have hr := actual_motion_hamilton_transport μ q p g h k m w inv hp
  have Hₚ : ηₚ.compContinuousLinearMap qₚ = (w p.val).compContinuousLinearMap jₚ :=
    (actual_tangent_pullbacks_equal μ q p h (w p.val) hp).symm
  have Hᵣ : ηᵣ.compContinuousLinearMap qᵣ = (w (r).val).compContinuousLinearMap jᵣ :=
    (actual_tangent_pullbacks_equal μ q r k (w (r).val) hr).symm
  have hq : qᵣ.comp B = qₚ := actual_motion_quotient_tangent μ q p g h k m
  have hj : jᵣ.comp B = (A).comp jₚ := actual_motion_inclusion_tangent μ q p g h k m
  apply (actual_adaptedProjection_pullback_injective μ q p h)
  change ηₚ.compContinuousLinearMap qₚ = ηᵣ.compContinuousLinearMap qₚ
  calc
    _ = (w p.val).compContinuousLinearMap jₚ := Hₚ
    _ = ((w (r).val).compContinuousLinearMap A).compContinuousLinearMap jₚ :=
      congrArg (fun S : NativeTwo E ↦ S.compContinuousLinearMap jₚ) inv.symm
    _ = (w (r).val).compContinuousLinearMap ((A).comp jₚ) := rfl
    _ = (w (r).val).compContinuousLinearMap (jᵣ.comp B) := by rw [hj]
    _ = ((w (r).val).compContinuousLinearMap jᵣ).compContinuousLinearMap B := rfl
    _ = (ηᵣ.compContinuousLinearMap qᵣ).compContinuousLinearMap B := by rw [Hᵣ]
    _ = ηᵣ.compContinuousLinearMap (qᵣ.comp B) := rfl
    _ = _ := by rw [hq]

/-- The actual printed expressions from the two charts give the same
number on two arbitrary vectors of the common quotient tangent space. -/
theorem actual_two_representative_literal_D_expression
    (inv : ambientMotionPreservesTensor μ q p g h k m w)
    (hp : NativeHamiltonAt μ q p h (w p.val)) (u v : F) :
    transverse (actualCoordinateTensor μ q p h (w p.val)) *
      ((Cₚ u) 0*(Cₚ v) 1-(Cₚ u) 1*(Cₚ v) 0) =
    transverse (actualCoordinateTensor μ q r k (w (r).val)) *
      ((Cᵣ u) 0*(Cᵣ v) 1-(Cᵣ u) 1*(Cᵣ v) 0) := by
  have hr := actual_motion_hamilton_transport μ q p g h k m w inv hp
  have he := congrArg (fun T : NativeTwo F ↦ T ![u,v])
    (actual_two_representative_coordinateTensors_equal μ q p g h k m w inv hp)
  have hₚ := coordinate_hamilton_from_actual μ q p h (w p.val) hp
  have hᵣ := coordinate_hamilton_from_actual μ q r k (w (r).val) hr
  have hu (C : F →L[ℝ] V 2) : (fun j : Fin 2 ↦ C (![u,v] j)) = ![C u,C v] :=
    funext (by intro j; fin_cases j <;> rfl)
  change reducedAt (actualCoordinateTensor μ q p h (w p.val)) (fun j : Fin 2 ↦ Cₚ (![u,v] j)) =
    reducedAt (actualCoordinateTensor μ q r k (w (r).val)) (fun j : Fin 2 ↦ Cᵣ (![u,v] j)) at he
  rw [hu Cₚ,hu Cᵣ] at he
  exact (reducedAt_evaluate _ hₚ _ _).symm.trans (he.trans (reducedAt_evaluate _ hᵣ _ _))

#print axioms actual_sameOrbit_class
#print axioms actual_motion_generator_tangent
#print axioms actual_motion_moment_tangent
#print axioms actual_motion_inclusion_tangent
#print axioms actual_motion_quotient_tangent
#print axioms actual_motion_hamilton_transport
#print axioms actual_two_representative_coordinateTensors_equal
#print axioms actual_two_representative_literal_D_expression

end CannasHarness.Ch23CircleFourRepresentativeCompatibility

