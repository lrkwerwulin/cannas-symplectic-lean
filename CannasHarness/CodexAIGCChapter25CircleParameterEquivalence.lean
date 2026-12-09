import CannasHarness.CodexAIGCChapter25CircleBaseWedge
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-! §25.5, physical PDF168:b004: actual smooth equivariant circle
parameters are linearly identified with the smooth real base functions.
No topological or Lie algebra structure on the gauge mapping group. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold Topology
open Set Function
namespace CannasHarness.Smooth.Ch25Curvature
open Ch27CP1Moment

local notation "C" => EuclideanSpace ℝ (Fin 1)
local notation "J" => 𝓡 1
local notation "R" => 𝓘(ℝ,ℝ)

variable {E M F B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace F B]

local notation "SmoothReal" => C^∞⟮𝓘(ℝ,F), B; R, ℝ⟯

private theorem circlePrincipalProjection_surjective
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π) :
    Surjective π := by
  intro b
  obtain ⟨U,s,_,hb,_,hs⟩ := hπ.exists_localSmoothSection b
  exact ⟨s b,hs b hb⟩

omit [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] in
private theorem circlePrincipalProjection_invariant
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (g : Circle) (p : M) : π (ψ.action g p) = π p := by
  have hp : ψ.action g p ∈ ψ.orbit p := ⟨g,rfl⟩
  rw [← hπ.fibers] at hp
  exact hp

private def circleDescendedParameterValue (ψ : SmoothAction C Circle E M)
    (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π) (ξ : GaugeParameterModule ψ)
    (b : B) : ℝ :=
  unitAngularCovector (ξ.1 ((circlePrincipalProjection_surjective ψ π hπ b).choose))

theorem circleDescendedParameterValue_comp_projection
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (ξ : GaugeParameterModule ψ) (p : M) :
    circleDescendedParameterValue ψ π hπ ξ (π p) = unitAngularCovector (ξ.1 p) := by
  let y := (circlePrincipalProjection_surjective ψ π hπ (π p)).choose
  have hy : π y = π p := (circlePrincipalProjection_surjective ψ π hπ (π p)).choose_spec
  have hm : y ∈ ψ.orbit p := by rw [← hπ.fibers p]; exact hy
  obtain ⟨g,hg⟩ := hm
  change ψ.action g p = y at hg
  change unitAngularCovector (ξ.1 y) = unitAngularCovector (ξ.1 p)
  have he : ξ.1 (ψ.action g p) = adjointCLM (D := C) g (ξ.1 p) := ξ.2.2 g p
  rw [hg,connectionAdjointCLM_eq_id_of_comm,ContinuousLinearMap.id_apply] at he
  rw [he]

/-- Genuine smooth descent by actual smooth local principal sections. -/
def circleDescendedGaugeParameter
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (ξ : GaugeParameterModule ψ) : SmoothReal := by
  let f := circleDescendedParameterValue ψ π hπ ξ
  refine ⟨f, ?_⟩
  intro b
  obtain ⟨U,s,hU,hb,hs,hS⟩ := hπ.exists_localSmoothSection b
  have hξ : ContMDiff 𝓘(ℝ,E) J ∞ ξ.1 := ξ.2.1
  have h₀ : ContMDiff 𝓘(ℝ,E) R ∞ (unitAngularCovector ∘ ξ.1) :=
    unitAngularCovector.contDiff.contMDiff.comp hξ
  have hloc := h₀.comp_contMDiffOn hs
  have he : EqOn f ((unitAngularCovector ∘ ξ.1) ∘ s) U := by
    intro z hz
    have h := circleDescendedParameterValue_comp_projection ψ π hπ ξ (s z)
    rw [hS z hz] at h
    exact h
  exact (hloc.congr he).contMDiffAt (hU.mem_nhds hb)

theorem circleDescendedGaugeParameter_apply_projection
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (ξ : GaugeParameterModule ψ) (p : M) :
    circleDescendedGaugeParameter ψ π hπ ξ (π p) = unitAngularCovector (ξ.1 p) :=
  circleDescendedParameterValue_comp_projection ψ π hπ ξ p

private def angularGeneratorMap : ℝ →L[ℝ] C :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight cp1CircleGenerator

private theorem angularGeneratorMap_rightInverse (r : ℝ) :
    unitAngularCovector (angularGeneratorMap r) = r := by
  change unitAngularCovector (r • cp1CircleGenerator) = r
  rw [map_smul,unitAngularCovector_apply_generator,smul_eq_mul,mul_one]

private theorem angularGeneratorMap_leftInverse (z : C) :
    angularGeneratorMap (unitAngularCovector z) = z := by
  have hs : Surjective unitAngularCovector :=
    fun r => ⟨angularGeneratorMap r, angularGeneratorMap_rightInverse r⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [finrank_euclideanSpace_fin,Module.finrank_self])).mpr hs
  exact angularGeneratorMap_rightInverse _

def circleLiftSmoothBaseParameter (ψ : SmoothAction C Circle E M)
    (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π) (u : SmoothReal) :
    GaugeParameterModule ψ := by
  refine ⟨angularGeneratorMap ∘ u ∘ π,
    angularGeneratorMap.contDiff.contMDiff.comp (u.contMDiff.comp hπ.projection_smooth), ?_⟩
  intro g p
  change angularGeneratorMap (u (π (ψ.action g p))) =
    adjointCLM (D := C) g (angularGeneratorMap (u (π p)))
  rw [circlePrincipalProjection_invariant ψ π hπ,
    connectionAdjointCLM_eq_id_of_comm,ContinuousLinearMap.id_apply]

/-- All smooth real base functions supply exactly the genuine smooth
circle parameters, with angular normalization on both directions. -/
def circleGaugeParameterLinearEquiv
    (ψ : SmoothAction C Circle E M) (π : M → B) (hπ : IsPrincipalBundle (F := F) ψ π) :
    SmoothReal ≃ₗ[ℝ] GaugeParameterModule ψ := by
  refine
    { toFun := circleLiftSmoothBaseParameter ψ π hπ
      invFun := circleDescendedGaugeParameter ψ π hπ
      map_add' := ?_
      map_smul' := ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro u v
    apply Subtype.ext
    funext p
    change angularGeneratorMap (u (π p) + v (π p)) =
      angularGeneratorMap (u (π p)) + angularGeneratorMap (v (π p))
    exact map_add _ _ _
  · intro r u
    apply Subtype.ext
    funext p
    change angularGeneratorMap (r • u (π p)) = r • angularGeneratorMap (u (π p))
    exact map_smul _ _ _
  · intro u
    apply ContMDiffMap.ext
    intro b
    obtain ⟨p,rfl⟩ := circlePrincipalProjection_surjective ψ π hπ b
    rw [circleDescendedGaugeParameter_apply_projection]
    exact angularGeneratorMap_rightInverse (u (π p))
  · intro ξ
    apply Subtype.ext
    funext p
    change angularGeneratorMap (circleDescendedGaugeParameter ψ π hπ ξ (π p)) = ξ.1 p
    rw [circleDescendedGaugeParameter_apply_projection]
    exact angularGeneratorMap_leftInverse (ξ.1 p)

#print axioms circleDescendedGaugeParameter
#print axioms circleDescendedGaugeParameter_apply_projection
#print axioms circleGaugeParameterLinearEquiv

theorem circleGaugeParameterLinearEquiv_matches_radianParameter
    {S : Type*} [TopologicalSpace S] [ChartedSpace Ch25IntegratedWedge.SurfaceModel S]
    (ψ : SmoothAction C Circle E M) (π : M → S)
    (hπ : IsPrincipalBundle (F := Ch25IntegratedWedge.SurfaceModel) ψ π)
    (u : C^∞⟮𝓘(ℝ,Ch25IntegratedWedge.SurfaceModel), S; R, ℝ⟯) :
    circleGaugeParameterLinearEquiv ψ π hπ u =
      circleRadianGaugeParameter ψ π hπ u u.contMDiff :=
  Subtype.ext rfl

#print axioms circleGaugeParameterLinearEquiv_matches_radianParameter
end CannasHarness.Smooth.Ch25Curvature
