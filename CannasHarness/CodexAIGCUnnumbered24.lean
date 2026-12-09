import CannasHarness.CodexAIGCReduction
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Reduction at other levels

Cannas da Silva, January 2006 revision, §24.4, printed pp. 149–150.
The shift by a coadjoint-fixed covector is an actual moment map for the
same action, with the same level-set inclusion and restricted action at
the new zero level. For an abelian Lie group every covector is fixed.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ, D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Fixed by the coadjoint action, expressed in the existing
identity-tangent coordinates and inverse-adjoint convention. -/
def CoadjointFixed (G : Type*) {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [Group G] [TopologicalSpace G] [ChartedSpace D G] (ξ : D →L[ℝ] ℝ) : Prop :=
  ∀ (g : G) (X : TangentSpace 𝓘(ℝ, D) (1 : G)), ξ (adjointAtOne g⁻¹ X) = ξ X

/-- The shift in the torus paragraph of §24.4. -/
def shiftedMomentMap (μ : M → D →L[ℝ] ℝ) (ξ : D →L[ℝ] ℝ) :
    M → D →L[ℝ] ℝ := fun p => μ p - ξ

@[simp] theorem shiftedMomentMap_eq_zero_iff (μ : M → D →L[ℝ] ℝ) (ξ : D →L[ℝ] ℝ)
    (p : M) : shiftedMomentMap μ ξ p = 0 ↔ μ p = ξ :=
  sub_eq_zero

/-- Subtracting a fixed covector preserves both the Hamiltonian
differential identity and coadjoint equivariance. -/
theorem IsMomentMap.shiftCoadjointFixed {ψ : SmoothAction D G E M}
    {w : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ}
    (hμ : IsMomentMap ψ w μ) (ξ : D →L[ℝ] ℝ) (hξ : CoadjointFixed G ξ) :
    IsMomentMap ψ w (shiftedMomentMap μ ξ) := by
  refine ⟨hμ.smooth.sub contMDiff_const, ?_, ?_⟩
  · intro X p v
    have hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun q : M => μ q X) :=
      hμ.smooth.clm_apply contMDiff_const
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
      ((fun q : M => μ q X) - (fun _ : M => ξ X)) p v = _
    rw [mfderiv_sub (hX.mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mfderiv_const]
    exact (congrArg (fun L : TangentSpace 𝓘(ℝ, E) p →L[ℝ] ℝ => L v)
      (sub_zero _)).trans (hμ.hamiltonian X p v)
  · intro g p X
    change μ (ψ.action g p) X - ξ X =
      μ p (adjointAtOne g⁻¹ X) - ξ (adjointAtOne g⁻¹ X)
    rw [hμ.equivariant, hξ]

/-- The old fixed level is preserved by the original action. -/
theorem IsMomentMap.fixedLevel_preserved {ψ : SmoothAction D G E M}
    {w : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ}
    (hμ : IsMomentMap ψ w μ) {ξ : D →L[ℝ] ℝ} (hξ : CoadjointFixed G ξ)
    (g : G) {p : M} (hp : μ p = ξ) : μ (ψ.action g p) = ξ := by
  ext X
  rw [hμ.equivariant, hp, hξ]

/-- Identifies the old level and the new zero level with the exact same
points and subspace topology, without changing their ambient inclusion. -/
def fixedLevelShiftHomeomorph (μ : M → D →L[ℝ] ℝ) (ξ : D →L[ℝ] ℝ) :
    {p : M // μ p = ξ} ≃ₜ {p : M // shiftedMomentMap μ ξ p = 0} :=
  (Homeomorph.refl M).subtype fun p => (shiftedMomentMap_eq_zero_iff μ ξ p).symm

@[simp] theorem fixedLevelShiftHomeomorph_val (μ : M → D →L[ℝ] ℝ) (ξ : D →L[ℝ] ℝ)
    (p : {p : M // μ p = ξ}) : (fixedLevelShiftHomeomorph μ ξ p).val = p.val := rfl

/-- The shifted restriction acts on representatives by the original action. -/
theorem fixedLevelShift_equivariant {ψ : SmoothAction D G E M} {w : SymplecticForm E M}
    {μ : M → D →L[ℝ] ℝ} (hμ : IsMomentMap ψ w μ)
    (ξ : D →L[ℝ] ℝ) (hξ : CoadjointFixed G ξ) (g : G) (p : {x : M // μ x = ξ}) :
    letI : MulAction G {x : M // shiftedMomentMap μ ξ x = 0} :=
      zeroLevelAction (hμ.shiftCoadjointFixed ξ hξ)
    fixedLevelShiftHomeomorph μ ξ ⟨ψ.action g p.val, hμ.fixedLevel_preserved hξ g p.property⟩ =
      g • fixedLevelShiftHomeomorph μ ξ p := Subtype.ext rfl

/-- The compact connected abelian case used for a torus needs no
restriction on the covector. The identity follows from conjugation. -/
theorem coadjointFixed_of_commGroup {A : Type*} [CommGroup A] [TopologicalSpace A]
    [ChartedSpace D A] (ξ : D →L[ℝ] ℝ) : CoadjointFixed A ξ := by
  intro g X
  have hc : (fun h : A => g⁻¹ * h * (g⁻¹)⁻¹) = id := by
    funext h
    simp [mul_comm g⁻¹ h, mul_assoc]
  unfold adjointAtOne
  rw [hc, mfderiv_id]
  rfl

#print axioms IsMomentMap.shiftCoadjointFixed
#print axioms fixedLevelShiftHomeomorph
#print axioms fixedLevelShift_equivariant
#print axioms coadjointFixed_of_commGroup

end CannasHarness.Smooth
