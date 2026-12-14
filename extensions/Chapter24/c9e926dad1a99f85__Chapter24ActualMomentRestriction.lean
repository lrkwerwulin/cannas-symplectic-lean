import CannasHarness.Chapter25ActualGaugeAdNaturalPairing
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Cannas §24.3 b010: moment restriction to the actual subgroup
action, with the real identity derivative and verified fundamental
field and coadjoint naturality. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Manifold Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch24NativeMomentRestriction

open Ch25CompactAdjoint

variable {C D E H G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group H] [TopologicalSpace H] [ChartedSpace C H]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]


def restrictionIdentityDerivative (i : H →* G) : C →L[ℝ] D := mfderiv 𝓘(ℝ,C) 𝓘(ℝ,D) i (1 : H)

/-- The actual restricted action on the identical original manifold. -/
def restrictedSmoothAction (i : H →* G) (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (i : H → G))
    (ψ : SmoothAction D G E M) : SmoothAction C H E M where
  action h p := ψ.action (i h) p
  one p := by
    rw [map_one,ψ.one]
  mul h k p := by
    rw [map_mul,ψ.mul]
  smooth := ψ.smooth.comp ((hi.comp contMDiff_fst).prodMk contMDiff_snd)

variable (i : H →* G)
variable (ψ : SmoothAction D G E M)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem restrictedSmoothAction_eval (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (i : H → G))
    (h : H) (p : M) :
    (restrictedSmoothAction (C := C) i hi ψ).action h p = ψ.action (i h) p := rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Exact chain rule for the actual fundamental vector fields, with
no naturality of generated fields supplied as input. -/
theorem restrictedSmoothAction_fundamental (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (i : H → G))
    (X : C) (p : M) :
    (restrictedSmoothAction (C := C) i hi ψ).fundamental X p =
      ψ.fundamental (restrictionIdentityDerivative (C := C) (D := D) i X) p := by
  let O : G → M := fun g ↦ ψ.action g p
  have ho : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ O := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have h := mfderiv_comp (I := 𝓘(ℝ,C)) (I' := 𝓘(ℝ,D)) (I'' := 𝓘(ℝ,E)) (1 : H)
    (ho.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))
  rw [map_one] at h
  exact DFunLike.congr_fun h X

theorem restrictedSmoothAction_symplectic (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (i : H → G))
    (w : SymplecticForm E M)
    (hψ : ψ.IsSymplectic w) : (restrictedSmoothAction (C := C) i hi ψ).IsSymplectic w :=
  fun h ↦ hψ (i h)

variable (μ : M → D →L[ℝ] ℝ)

def restrictedMoment : M → C →L[ℝ] ℝ :=
  fun p ↦ (μ p).comp (restrictionIdentityDerivative (C := C) (D := D) i)

omit [TopologicalSpace M] in
theorem restrictedMoment_eval (p : M) (X : C) :
    restrictedMoment (C := C) i μ p X = μ p (restrictionIdentityDerivative (C := C) (D := D) i X) := rfl

variable [LieGroup 𝓘(ℝ,C) ∞ H] [LieGroup 𝓘(ℝ,D) ∞ G]

/-- The native pullback moment map is smooth, paired to the literal
restricted fundamental field, and genuinely coadjoint-equivariant. -/
theorem restrictedMoment_isMomentMap (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (i : H → G))
    (w : SymplecticForm E M)
    (hμ : IsMomentMap ψ w μ) :
    IsMomentMap (restrictedSmoothAction (C := C) i hi ψ) w (restrictedMoment (C := C) i μ) := by
  let T : (D →L[ℝ] ℝ) →L[ℝ] (C →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ C D ℝ).flip (restrictionIdentityDerivative (C := C) (D := D) i)
  refine ⟨T.contMDiff.comp hμ.smooth,?_,?_⟩
  · intro X p v
    rw [restrictedSmoothAction_fundamental]
    exact hμ.hamiltonian (restrictionIdentityDerivative (C := C) (D := D) i X) p v
  · intro h p X
    change μ (ψ.action (i h) p) (restrictionIdentityDerivative (C := C) (D := D) i X) =
      μ p (restrictionIdentityDerivative (C := C) (D := D) i (adjointAtOne (D := C) h⁻¹ X))
    have hn := identityTangentAd_natural i hi h⁻¹ X
    change restrictionIdentityDerivative (C := C) (D := D) i (adjointAtOne (D := C) h⁻¹ X) =
      adjointAtOne (D := D) (i h⁻¹) (restrictionIdentityDerivative (C := C) (D := D) i X) at hn
    rw [hμ.equivariant,hn,map_inv]

omit [LieGroup 𝓘(ℝ,C) ∞ H] [LieGroup 𝓘(ℝ,D) ∞ G] [TopologicalSpace M] in
/-- The actual zero fiber precisely annihilates the actual image of the
identity derivative, the input for a later residual dual factoration. -/
theorem restrictedMoment_zero_iff (p : M) :
    restrictedMoment (C := C) i μ p = 0 ↔
      ∀ d : D, d ∈ LinearMap.range (restrictionIdentityDerivative (C := C) (D := D) i).toLinearMap → μ p d = 0 := by
  constructor
  · intro h d ⟨x,hx⟩
    have hd : restrictionIdentityDerivative (C := C) (D := D) i x = d := hx
    rw [← hd]
    exact DFunLike.congr_fun h x
  · intro h
    ext x
    exact h _ ⟨x,rfl⟩

section ActualSubgroup

variable (N : Subgroup G) [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]


/-- Specialize to the actual subgroup with its induced topology and
native smooth inclusion. The derivative is of its actual value map. -/
theorem actualSubgroupRestrictedMoment_isMomentMap (hN : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (N.subtype : N → G))
    (w : SymplecticForm E M)
    (hμ : IsMomentMap ψ w μ) :
    IsMomentMap (restrictedSmoothAction (C := C) N.subtype hN ψ) w
      (fun p ↦ (μ p).comp (mfderiv 𝓘(ℝ,C) 𝓘(ℝ,D) (Subtype.val : N → G) (1 : N))) :=
  restrictedMoment_isMomentMap N.subtype ψ μ hN w hμ

omit [LieGroup 𝓘(ℝ,D) ∞ G] [LieGroup 𝓘(ℝ,C) ∞ N]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actualSubgroupFundamental (hN : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (N.subtype : N → G))
    (X : C) (p : M) :
    (restrictedSmoothAction (C := C) N.subtype hN ψ).fundamental X p =
      ψ.fundamental ((mfderiv 𝓘(ℝ,C) 𝓘(ℝ,D) (Subtype.val : N → G) (1 : N)) X) p :=
  restrictedSmoothAction_fundamental N.subtype ψ hN X p

end ActualSubgroup

#print axioms restrictedSmoothAction_eval
#print axioms restrictedSmoothAction_fundamental
#print axioms restrictedSmoothAction_symplectic
#print axioms restrictedMoment_eval
#print axioms restrictedMoment_isMomentMap
#print axioms restrictedMoment_zero_iff
#print axioms actualSubgroupRestrictedMoment_isMomentMap
#print axioms actualSubgroupFundamental
end CannasHarness.Smooth.Ch24NativeMomentRestriction

