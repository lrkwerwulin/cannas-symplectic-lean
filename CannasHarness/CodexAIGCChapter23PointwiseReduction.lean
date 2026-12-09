import CannasHarness.CodexAIGCChapter23ZeroPullback
import CannasHarness.Expansion3000.Reduction
import CannasHarness.Expansion3000.LinearMaps

/-! Cannas da Silva §23.2 PDF150:b008–009, PDF151:b001:
the native tangent quotient of the actual regular zero level by its true
infinitesimal orbit directions has the canonical nondegenerate alternating form.
This is pointwise, not a smooth quotient construction. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.Ch23MomentImage
open Ch27RegularMomentKernel
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable (ψ : SmoothAction D G E M) (η : SymplecticForm E M)
variable (μ : M → D →L[ℝ] ℝ)
local notation "Z" => {x : M // μ x = 0}
local notation "Q" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ (D →L[ℝ] ℝ)))

private abbrev push (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (p : Z) : Q →L[ℝ] E :=
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,E) (Subtype.val : Z → M) p

/-- Actual infinitesimal orbit directions in the installed level tangent. -/
def levelOrbitDirections (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (p : Z) : Submodule ℝ Q :=
  (orbitLinear ψ p.val).range.comap (push ψ η μ h hr p).toLinearMap

/-- The native pulled-back tangent pairing, as a bilinear form. -/
def levelBilin (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (p : Z) : LinearMap.BilinForm ℝ Q :=
  Linear.pullback (nativeBilin η p.val) (push ψ η μ h hr p).toLinearMap

theorem levelBilin_eq_eval (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (p : Z) (u v : Q) :
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    levelBilin ψ η μ h hr p u v = (zeroLevelPullback ψ η μ h hr).eval₂ p u v := by
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  let L := push ψ η μ h hr p
  rw [levelBilin, Linear.pullback_apply]
  change nativeBilin η p.val (L u) (L v) = _
  rw [nativeBilin_apply]
  let W : E [⋀^Fin 2]→L[ℝ] ℝ := η.form p.val
  change W ![L u,L v] = W (L ∘ (![u,v] : Fin 2 → Q))
  congr 1
  funext j
  fin_cases j <;> rfl

private theorem levelBilin_skew (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (p : Z) (u v : Q) :
    levelBilin ψ η μ h hr p u v = -levelBilin ψ η μ h hr p v u := by
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  rw [levelBilin_eq_eval, levelBilin_eq_eval]
  let A : Q [⋀^Fin 2]→L[ℝ] ℝ := zeroLevelPullback ψ η μ h hr p
  have H := A.toAlternatingMap.map_swap (v := ![v,u]) (by decide : (0 : Fin 2) ≠ 1)
  have he : (![v,u] : Fin 2 → Q) ∘ Equiv.swap 0 1 = ![u,v] := by
    funext j
    fin_cases j <;> rfl
  change A ![u,v] = -A ![v,u]
  change A (![v,u] ∘ Equiv.swap 0 1) = -A ![v,u] at H
  rwa [he] at H

private theorem orbit_eq_kernel (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (p : Z) :
    levelOrbitDirections ψ η μ h hr p = (levelBilin ψ η μ h hr p).ker := by
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  ext u
  rw [LinearMap.mem_ker, LinearMap.ext_iff]
  change push ψ η μ h hr p u ∈ (orbitLinear ψ p.val).range ↔ ∀ v, levelBilin ψ η μ h hr p u v = 0
  have H := (zeroLevelPullback_radical_iff_orbit ψ η μ h hr p u).symm
  change push ψ η μ h hr p u ∈ (orbitLinear ψ p.val).range ↔
    ∀ v : Q, (zeroLevelPullback ψ η μ h hr).eval₂ p u v = 0 at H
  simpa only [levelBilin_eq_eval] using H

private theorem orbit_le_right_kernel (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (p : Z) :
    levelOrbitDirections ψ η μ h hr p ≤ (levelBilin ψ η μ h hr p).flip.ker := by
  rw [orbit_eq_kernel]
  intro u hu
  apply LinearMap.ext
  intro v
  change levelBilin ψ η μ h hr p v u = 0
  rw [levelBilin_skew ψ η μ h hr p v u]
  have H : levelBilin ψ η μ h hr p u = 0 := hu
  rw [H]
  change -(0 : ℝ) = 0
  exact neg_zero

/-- The genuine descended form on the actual orbit-direction quotient
of the installed level tangent model. -/
def pointwiseReducedBilin (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (p : Z) : LinearMap.BilinForm ℝ (Q ⧸ levelOrbitDirections ψ η μ h hr p) :=
  Linear.quotientForm (levelBilin ψ η μ h hr p) (levelOrbitDirections ψ η μ h hr p)
    (orbit_eq_kernel ψ η μ h hr p).le (orbit_le_right_kernel ψ η μ h hr p)

theorem pointwiseReducedBilin_eval (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (p : Z) (u v : Q) :
    letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
    pointwiseReducedBilin ψ η μ h hr p (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      (zeroLevelPullback ψ η μ h hr).eval₂ p u v :=
  levelBilin_eq_eval ψ η μ h hr p u v

theorem pointwiseReducedBilin_isAlt_nondegenerate (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (p : Z) :
    (pointwiseReducedBilin ψ η μ h hr p).IsAlt ∧
      (pointwiseReducedBilin ψ η μ h hr p).Nondegenerate := by
  constructor
  · exact Linear.quotientForm_isAlt _ _ _ _ (levelBilin_skew ψ η μ h hr p)
  · exact Linear.quotientForm_nondegenerate _ _ _ _ (levelBilin_skew ψ η μ h hr p)
      (orbit_eq_kernel ψ η μ h hr p)

private def asAlternatingTwo {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) : V [⋀^Fin 2]→ₗ[ℝ] ℝ :=
  (2 : ℝ)⁻¹ • AlternatingMap.alternatizeUncurryFin
    { toFun := fun v ↦ AlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (B v)
      map_add' := by
        intro u v
        ext x
        exact congrArg (fun L : V →ₗ[ℝ] ℝ ↦ L (x 0)) (B.map_add u v)
      map_smul' := by
        intro t u
        ext x
        exact congrArg (fun L : V →ₗ[ℝ] ℝ ↦ L (x 0)) (B.map_smul t u) }

private theorem asAlternatingTwo_eval {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hs : ∀ u v, B u v = -B v u) (u v : V) :
    asAlternatingTwo B ![u,v] = B u v := by
  simp only [asAlternatingTwo, AlternatingMap.smul_apply, AlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.val_succ, Fin.val_zero, pow_zero, zero_add, pow_one, one_smul, neg_smul, smul_eq_mul]
  change ((2 : ℝ)⁻¹) * (B u v + -B v u) = B u v
  rw [hs v u]
  ring

/-- The genuine dropped tensor is also packaged as a native alternating
map on the algebraic tangent quotient. -/
def pointwiseReducedAlternating (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (p : Z) : (Q ⧸ levelOrbitDirections ψ η μ h hr p) [⋀^Fin 2]→ₗ[ℝ] ℝ :=
  asAlternatingTwo (pointwiseReducedBilin ψ η μ h hr p)

theorem pointwiseReducedAlternating_eval (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (p : Z) (u v : Q ⧸ levelOrbitDirections ψ η μ h hr p) :
    pointwiseReducedAlternating ψ η μ h hr p ![u,v] =
      pointwiseReducedBilin ψ η μ h hr p u v :=
  asAlternatingTwo_eval _ (Linear.quotientForm_skew _ _ _ _
    (levelBilin_skew ψ η μ h hr p)) u v

#print axioms pointwiseReducedAlternating
#print axioms pointwiseReducedAlternating_eval
#print axioms pointwiseReducedBilin
#print axioms pointwiseReducedBilin_eval
#print axioms pointwiseReducedBilin_isAlt_nondegenerate
end CannasHarness.Smooth.Ch23MomentImage
