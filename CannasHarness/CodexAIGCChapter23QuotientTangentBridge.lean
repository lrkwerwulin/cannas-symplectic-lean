import CannasHarness.CodexAIGCChapter23PointwiseReduction

/-! Cannas da Silva §23.2 PDF151:b001, applied in §23.3 PDF153:b004:
at a supplied smooth quotient projection whose differential is onto and whose
kernel is the true infinitesimal orbit subspace, the orbit quotient identifies
with the target tangent space and transports its canonical two-form uniquely.
This does not construct the quotient or establish those projection hypotheses. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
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

variable {F N : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace N] [ChartedSpace F N]

def reductionProjectionDifferential (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (π : Z → N) (p : Z) : Q →L[ℝ] F := by
  letI := regularFiberChartedSpace (E := E) μ 0 h.smooth hr
  exact mfderiv 𝓘(ℝ,Q) 𝓘(ℝ,F) π p

private theorem exists_linearSection (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (π : Z → N) (p : Z)
    (hs : Function.Surjective (reductionProjectionDifferential ψ η μ (F := F) h hr π p)) :
    ∃ s : F →L[ℝ] Q, Function.RightInverse s (reductionProjectionDifferential ψ η μ (F := F) h hr π p) := by
  obtain ⟨s, hs'⟩ := ((reductionProjectionDifferential ψ η μ (F := F) h hr π p)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  exact ⟨s, fun u ↦ DFunLike.congr_fun hs' u⟩

def orbitQuotientTangentEquiv (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (π : Z → N) (p : Z)
    (hs : Function.Surjective (reductionProjectionDifferential ψ η μ (F := F) h hr π p)) (hk : ((reductionProjectionDifferential ψ η μ (F := F) h hr π p)).toLinearMap.ker = (levelOrbitDirections ψ η μ h hr p)) :
    (Q ⧸ (levelOrbitDirections ψ η μ h hr p)) ≃L[ℝ] F := by
  let d : Q →L[ℝ] F := (reductionProjectionDifferential ψ η μ (F := F) h hr π p)
  have hker : (levelOrbitDirections ψ η μ h hr p) = d.toLinearMap.ker := Eq.symm hk
  let e₁ : (Q ⧸ (levelOrbitDirections ψ η μ h hr p)) ≃ₗ[ℝ] (Q ⧸ d.toLinearMap.ker) := Submodule.quotEquivOfEq _ _ hker
  let e₂ : (Q ⧸ d.toLinearMap.ker) ≃ₗ[ℝ] F := d.toLinearMap.quotKerEquivOfSurjective hs
  let O := levelOrbitDirections ψ η μ h hr p
  let e := e₁.trans e₂
  have he (u : Q) : e (O.mkQ u) = d u := by
    change d.toLinearMap.quotKerEquivOfSurjective hs
      (Submodule.quotEquivOfEq _ _ hker (Submodule.Quotient.mk u)) = d u
    rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
    rfl
  let s := (exists_linearSection ψ η μ (F := F) h hr π p hs).choose
  have hsec := (exists_linearSection ψ η μ (F := F) h hr π p hs).choose_spec
  refine { toLinearEquiv := e, continuous_toFun := ?_, continuous_invFun := ?_ }
  · apply O.isQuotientMap_mkQ.continuous_iff.mpr
    exact d.continuous.congr (fun u ↦ (he u).symm)
  · apply (O.continuous_mkQ.comp s.continuous).congr
    intro x
    apply e.injective
    change e (O.mkQ (s x)) = e (e.symm x)
    rw [LinearEquiv.apply_symm_apply, he]
    exact hsec x

theorem orbitQuotientTangentEquiv_mk (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (π : Z → N) (p : Z)
    (hs : Function.Surjective (reductionProjectionDifferential ψ η μ (F := F) h hr π p)) (hk : ((reductionProjectionDifferential ψ η μ (F := F) h hr π p)).toLinearMap.ker = (levelOrbitDirections ψ η μ h hr p)) (u : Q) :
    orbitQuotientTangentEquiv ψ η μ h hr π p hs hk (Submodule.Quotient.mk u) = (reductionProjectionDifferential ψ η μ (F := F) h hr π p) u := by
  change ((reductionProjectionDifferential ψ η μ (F := F) h hr π p)).toLinearMap.quotKerEquivOfSurjective hs
    (Submodule.quotEquivOfEq _ _ (Eq.symm hk) (Submodule.Quotient.mk u)) = (reductionProjectionDifferential ψ η μ (F := F) h hr π p) u
  rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

def reductionTargetAlternating (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (π : Z → N) (p : Z)
    (hs : Function.Surjective (reductionProjectionDifferential ψ η μ (F := F) h hr π p)) : F [⋀^Fin 2]→L[ℝ] ℝ :=
  ((zeroLevelPullback ψ η μ h hr p) : Q [⋀^Fin 2]→L[ℝ] ℝ).compContinuousLinearMap (exists_linearSection ψ η μ h hr π p hs).choose

theorem reductionTargetAlternating_transport (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (π : Z → N) (p : Z)
    (hs : Function.Surjective (reductionProjectionDifferential ψ η μ (F := F) h hr π p)) (hk : ((reductionProjectionDifferential ψ η μ (F := F) h hr π p)).toLinearMap.ker = (levelOrbitDirections ψ η μ h hr p)) (x : Fin 2 → F) :
    reductionTargetAlternating ψ η μ h hr π p hs x =
      (pointwiseReducedAlternating ψ η μ h hr p) ((orbitQuotientTangentEquiv ψ η μ h hr π p hs hk).symm ∘ x) := by
  let s := (exists_linearSection ψ η μ h hr π p hs).choose
  have hs' := (exists_linearSection ψ η μ h hr π p hs).choose_spec
  have hrep (j : Fin 2) :
      (orbitQuotientTangentEquiv ψ η μ h hr π p hs hk).symm (x j) =
      Submodule.Quotient.mk (s (x j)) := by
    apply (orbitQuotientTangentEquiv ψ η μ h hr π p hs hk).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, orbitQuotientTangentEquiv_mk]
    exact (hs' (x j)).symm
  have hx : ((orbitQuotientTangentEquiv ψ η μ h hr π p hs hk).symm ∘ x) =
      ![Submodule.Quotient.mk (s (x 0)), Submodule.Quotient.mk (s (x 1))] := by
    funext j
    change (orbitQuotientTangentEquiv ψ η μ h hr π p hs hk).symm (x j) = _
    fin_cases j <;> exact hrep _
  rw [hx, pointwiseReducedAlternating_eval, pointwiseReducedBilin_eval]
  change (zeroLevelPullback ψ η μ h hr p) (s ∘ x) = (zeroLevelPullback ψ η μ h hr p) ![s (x 0), s (x 1)]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem reductionTargetAlternating_pullback (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (π : Z → N) (p : Z)
    (hs : Function.Surjective (reductionProjectionDifferential ψ η μ (F := F) h hr π p)) (hk : ((reductionProjectionDifferential ψ η μ (F := F) h hr π p)).toLinearMap.ker = (levelOrbitDirections ψ η μ h hr p)) :
    (reductionTargetAlternating ψ η μ h hr π p hs).compContinuousLinearMap (reductionProjectionDifferential ψ η μ (F := F) h hr π p) = (zeroLevelPullback ψ η μ h hr p) := by
  ext x
  change reductionTargetAlternating ψ η μ h hr π p hs ((reductionProjectionDifferential ψ η μ (F := F) h hr π p) ∘ x) = _
  rw [reductionTargetAlternating_transport ψ η μ h hr π p hs hk]
  have hrep (j : Fin 2) :
      (orbitQuotientTangentEquiv ψ η μ h hr π p hs hk).symm ((reductionProjectionDifferential ψ η μ (F := F) h hr π p) (x j)) =
      Submodule.Quotient.mk (x j) := by
    apply (orbitQuotientTangentEquiv ψ η μ h hr π p hs hk).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, orbitQuotientTangentEquiv_mk]
  have hx : ((orbitQuotientTangentEquiv ψ η μ h hr π p hs hk).symm ∘ ((reductionProjectionDifferential ψ η μ (F := F) h hr π p) ∘ x)) =
      ![Submodule.Quotient.mk (x 0), Submodule.Quotient.mk (x 1)] := by
    funext j
    change (orbitQuotientTangentEquiv ψ η μ h hr π p hs hk).symm ((reductionProjectionDifferential ψ η μ (F := F) h hr π p) (x j)) = _
    fin_cases j <;> exact hrep _
  rw [hx, pointwiseReducedAlternating_eval, pointwiseReducedBilin_eval]
  change (zeroLevelPullback ψ η μ h hr p) ![x 0, x 1] = (zeroLevelPullback ψ η μ h hr p) x
  congr 1
  funext j
  fin_cases j <;> rfl

theorem reductionTargetAlternating_unique (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (π : Z → N) (p : Z)
    (hs : Function.Surjective (reductionProjectionDifferential ψ η μ (F := F) h hr π p)) (hk : ((reductionProjectionDifferential ψ η μ (F := F) h hr π p)).toLinearMap.ker = (levelOrbitDirections ψ η μ h hr p)) (B : F [⋀^Fin 2]→L[ℝ] ℝ)
    (hB : B.compContinuousLinearMap (reductionProjectionDifferential ψ η μ (F := F) h hr π p) = (zeroLevelPullback ψ η μ h hr p)) :
    B = reductionTargetAlternating ψ η μ h hr π p hs := by
  ext x
  let y : Fin 2 → Q := fun j ↦ (hs (x j)).choose
  have hxy : (reductionProjectionDifferential ψ η μ (F := F) h hr π p) ∘ y = x := funext fun j ↦ (hs (x j)).choose_spec
  rw [← hxy]
  exact (DFunLike.congr_fun hB y).trans
    (DFunLike.congr_fun (reductionTargetAlternating_pullback ψ η μ h hr π p hs hk) y).symm

theorem reductionTargetAlternating_nondegenerate (h : IsMomentMap ψ η μ)
    (hr : ∀ p : Z, Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,D →L[ℝ] ℝ) μ p.val))
    (π : Z → N) (p : Z)
    (hs : Function.Surjective (reductionProjectionDifferential ψ η μ (F := F) h hr π p)) (hk : ((reductionProjectionDifferential ψ η μ (F := F) h hr π p)).toLinearMap.ker = (levelOrbitDirections ψ η μ h hr p)) (u : F)
    (hu : ∀ v : F, reductionTargetAlternating ψ η μ h hr π p hs ![u,v] = 0) : u = 0 := by
  let e := orbitQuotientTangentEquiv ψ η μ h hr π p hs hk
  have hz : e.symm u = 0 :=
    (pointwiseReducedBilin_isAlt_nondegenerate ψ η μ h hr p).2.1 _ (by
      intro v
      have hv := hu (e v)
      rw [reductionTargetAlternating_transport ψ η μ h hr π p hs hk] at hv
      have he : e.symm ∘ (![u,e v] : Fin 2 → F) = ![e.symm u,v] := by
        funext j
        fin_cases j
        · rfl
        · exact e.symm_apply_apply v
      change pointwiseReducedAlternating ψ η μ h hr p (e.symm ∘ ![u,e v]) = 0 at hv
      rwa [he, pointwiseReducedAlternating_eval] at hv)
  exact e.symm.injective (hz.trans e.symm.map_zero.symm)

#print axioms reductionProjectionDifferential
#print axioms reductionTargetAlternating
#print axioms reductionTargetAlternating_nondegenerate
#print axioms orbitQuotientTangentEquiv
#print axioms orbitQuotientTangentEquiv_mk
#print axioms reductionTargetAlternating_transport
#print axioms reductionTargetAlternating_pullback
#print axioms reductionTargetAlternating_unique
end CannasHarness.Smooth.Ch23MomentImage
