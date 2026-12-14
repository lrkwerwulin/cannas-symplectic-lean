import CannasHarness.Chapter24ActualNativeRegularLocus
import CannasHarness.Chapter24ActualResidualZeroRegular

/-! Cannas §24.3 b010: a true invariant OPEN neighborhood of the
original zero fiber on which the actual first moment is regular.
This does not install or postulate a free smooth first quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch24ActualFirstRegular

open Ch24ActualFreeOrbit Ch24ActualResidualRegular Ch24ActualNativeRegularLocus
open Ch24NativeMomentRestriction Ch25CompactAdjoint

variable {C D E G M : Type}
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "IC" => 𝓘(ℝ,C)
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)
local notation "IDdual" => 𝓘(ℝ,D →L[ℝ] ℝ)
local notation "ICdual" => 𝓘(ℝ,C →L[ℝ] ℝ)

section GroupInclusion

variable (N : Subgroup G) [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (N.subtype : N → G))

include hi in
/-- The actual subgroup value map has injective identity derivative:
view it as the actual free orbit map of N acting on G by left
translation. No auxiliary linear marking of Lie algebras is given. -/
theorem actual_subgroup_identityDerivative_injective :
    Injective (restrictionIdentityDerivative (C := C) (D := D) N.subtype) := by
  have hs : ContMDiff ((IC).prod ID) ID ∞ (fun p : N × G ↦ p.1.val * p.2) := by
    have hfst : ContMDiff ((IC).prod ID) ID ∞ (fun p : N × G ↦ p.1.val) :=
      hi.comp contMDiff_fst
    have hsnd : ContMDiff ((IC).prod ID) ID ∞ (fun p : N × G ↦ p.2) := contMDiff_snd
    exact hfst.mul hsnd
  let a : SmoothAction C N D G :=
    { action := fun n g ↦ n.val * g
      one := fun g ↦ one_mul g
      mul := fun n k g ↦ mul_assoc n.val k.val g
      smooth := hs }
  have ha (n : N) (hn : a.action n (1 : G) = 1) : n = 1 :=
    Subtype.ext ((mul_one n.val).symm.trans hn)
  have hh := actualFreeOrbitGenerator_injective a (1 : G) ha
  change Injective (fun X : C ↦
    mfderiv IC ID (fun n : N ↦ n.val * (1 : G)) 1 X) at hh
  rw [show (fun n : N ↦ n.val * (1 : G)) = (N.subtype : N → G) from
    funext fun n ↦ mul_one n.val] at hh
  exact hh

end GroupInclusion

variable (ψ : SmoothAction D G E M)
  (w : SymplecticForm E M) (μ : M → D →L[ℝ] ℝ)
  (hm : IsMomentMap ψ w μ)

omit [FiniteDimensional ℝ D] in
include hm in
/-- Along the actual original group action, full regularity transports
by differentiating the original coadjoint equivariance, not by a
hypothesis on the regular locus. -/
theorem originalMoment_regular_translate (g : G) (x : M)
    (h : Surjective (mfderiv IE IDdual μ x)) :
    Surjective (mfderiv IE IDdual μ (ψ.action g x)) := by
  let a : M → M := ψ.action g
  let B : D ≃L[ℝ] D := identityTangentAdEquiv g⁻¹
  let T : (D →L[ℝ] ℝ) →L[ℝ] (D →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ D D ℝ).flip B.toContinuousLinearMap
  have hA : ContMDiff IE IE ∞ a := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hT : ContMDiff IDdual IDdual ∞ T := T.contMDiff
  have he : μ ∘ a = T ∘ μ := by
    funext y
    ext v
    exact hm.equivariant g y v
  have d₁ := mfderiv_comp (I := IE) (I' := IE) (I'' := IDdual) x
    (hm.smooth.mdifferentiableAt (by simp)) (hA.mdifferentiableAt (by simp))
  have d₂ := mfderiv_comp (I := IE) (I' := IDdual) (I'' := IDdual) x
    (hT.mdifferentiableAt (by simp)) (hm.smooth.mdifferentiableAt (by simp))
  rw [he] at d₁
  rw [T.mfderiv_eq] at d₂
  intro η
  change D →L[ℝ] ℝ at η
  obtain ⟨v,hv⟩ := h (η.comp B.symm.toContinuousLinearMap)
  refine ⟨mfderiv IE IE a x v,(DFunLike.congr_fun (d₁.symm.trans d₂) v).trans ?_⟩
  change T (mfderiv IE IDdual μ x v) = η
  rw [hv]
  ext t
  change η (B.symm (B t)) = η t
  rw [B.symm_apply_apply]

section RestrictedRegular

variable (N : Subgroup G) [ChartedSpace C N] [LieGroup 𝓘(ℝ,C) ∞ N]
  (hi : ContMDiff 𝓘(ℝ,C) 𝓘(ℝ,D) ∞ (N.subtype : N → G))

local notation "fN" => restrictedMoment (C := C) N.subtype μ

include hi hm in
/-- The literal first-moment derivative is onto wherever the literal
full derivative is onto. The genuine di is injective, hence the actual
dual restriction in the chain rule is onto. -/
theorem actualFirstMoment_regular_of_full (x : M)
    (hx : Surjective (mfderiv IE IDdual μ x)) :
    Surjective (mfderiv IE ICdual fN x) := by
  let d : C →L[ℝ] D := restrictionIdentityDerivative (C := C) (D := D) N.subtype
  have hd : Injective d := actual_subgroup_identityDerivative_injective N hi
  let l : D →L[ℝ] C := d.toLinearMap.leftInverse.toContinuousLinearMap
  have hl (v : C) : l (d v) = v :=
    d.toLinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hd) v
  let T : (D →L[ℝ] ℝ) →L[ℝ] (C →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ C D ℝ).flip d
  have hT : ContMDiff IDdual ICdual ∞ T := T.contMDiff
  have h₁ := mfderiv_comp (I := IE) (I' := IDdual) (I'' := ICdual) x
    (hT.mdifferentiableAt (by simp)) (hm.smooth.mdifferentiableAt (by simp))
  rw [T.mfderiv_eq] at h₁
  intro η
  change C →L[ℝ] ℝ at η
  obtain ⟨v,hv⟩ := hx (η.comp l)
  refine ⟨v,(DFunLike.congr_fun h₁ v).trans ?_⟩
  change T (mfderiv IE IDdual μ x v) = η
  rw [hv]
  ext t
  change η (l (d t)) = η t
  rw [hl]

include hi hm in
/-- Pointwise actual first regularity at the original zero fiber. -/
theorem actualFirstMoment_regular_at_originalZero
    (hf : ∀ x : M, μ x = 0 → ∀ g : G, ψ.action g x = x → g = 1)
    (x : M) (hx : μ x = 0) :
    Surjective (mfderiv IE ICdual fN x) :=
  actualFirstMoment_regular_of_full ψ w μ hm N hi x
    (actualMomentDerivative_surjective_of_free ψ w μ hm x (hf x hx))

include hi hm in
/-- At the true original zero level, use the open invariant full
regular locus to obtain a true neighborhood with first-moment
regularity; do not claim that this neighborhood is a free locus. -/
theorem actualFirstMoment_invariant_open_regular_window
    (hf : ∀ x : M, μ x = 0 → ∀ g : G, ψ.action g x = x → g = 1) :
    ∃ U : Set M, U = {x : M | Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ x)} ∧
      IsOpen U ∧ μ ⁻¹' {0} ⊆ U ∧
      (∀ g x, x ∈ U → ψ.action g x ∈ U) ∧
      ∀ x ∈ U, Surjective (mfderiv IE ICdual fN x) := by
  let U := {x : M | Surjective (mfderiv IE IDdual μ x)}
  refine ⟨U,rfl,native_regular_locus_isOpen μ hm.smooth,?_,
    originalMoment_regular_translate ψ w μ hm,?_⟩
  · intro x hx
    exact actualMomentDerivative_surjective_of_free ψ w μ hm x (hf x hx)
  · exact fun x hx ↦ actualFirstMoment_regular_of_full ψ w μ hm N hi x hx

#print axioms actualFirstMoment_regular_of_full
#print axioms actualFirstMoment_regular_at_originalZero
#print axioms actualFirstMoment_invariant_open_regular_window
end RestrictedRegular

#print axioms actual_subgroup_identityDerivative_injective
#print axioms originalMoment_regular_translate
end CannasHarness.Smooth.Ch24ActualFirstRegular
