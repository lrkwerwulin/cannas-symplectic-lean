import CannasHarness.CodexAIGCChapter24NativeFiniteBranchPullback

/-! Compatibility across actual common-refinement arrows and, more
strongly, all smooth orbit-preserving maps between the true disks.
No smooth choice of transporter is imposed on these maps. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Topology ChartedSpace
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch24FiniteStabilizer

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {ψ : SmoothAction D G E M} {η : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ}
  {p₀ p₁ : M}
  {P₀ : E →L[ℝ] (orbitLinear ψ p₀).range} {P₁ : E →L[ℝ] (orbitLinear ψ p₁).range}
  {K₀ K₁ : Type*} [NormedAddCommGroup K₀] [NormedSpace ℝ K₀] [FiniteDimensional ℝ K₀]
  [NormedAddCommGroup K₁] [NormedSpace ℝ K₁] [FiniteDimensional ℝ K₁]
  {S₀ : NativeSmoothOverlapDisk ψ μ p₀ P₀ K₀}
  {S₁ : NativeSmoothOverlapDisk ψ μ p₁ P₁ K₁}

/-- A smooth map between genuine open slices that preserves each
ambient orbit pulls back the target reduced form. Pointwise orbit
preservation suffices: a canonical local lift gives one smooth
reference, and its discrepancy with the given lift is finite. -/
theorem NativeSmoothOverlapDisk.restrictedForm_pullback_of_orbit_preserving
    [Finite ↥(ψ.stabilizer p₁)]
    (hμ : IsMomentMap ψ η μ) (hα : ψ.IsSymplectic η)
    (f : K₀ → K₁) (U : Set K₀) (hU : IsOpen U) (hUS : U ⊆ S₀.disk)
    (hf : ContDiffOn ℝ ∞ f U) (hfT : MapsTo f U S₁.disk)
    (hMove : ∀ u ∈ U, ∃ g : G, ψ.action g (S₀.param u) = S₁.param (f u)) :
    EqOn (nativeEuclideanPullback f (S₁.restrictedForm η))
      (fun u ↦ (S₀.restrictedForm η u : K₀ [⋀^Fin 2]→L[ℝ] ℝ)) U := by
  intro u hu
  obtain ⟨g,hg⟩ := hMove u hu
  obtain ⟨Q⟩ := exists_nativeOverlapLiftPatch S₀ S₁ hμ u (hUS hu) (f u) (hfT hu) g hg
  let V := U ∩ Q.domain
  let L := nativeOverlapLift S₀ S₁ g
  have hBranch : ∀ x ∈ V, ∃ k : ψ.stabilizer p₁, f x = S₁.linear k (L x) := by
    intro x hx
    obtain ⟨r,hr⟩ := hMove x hx.1
    let t := S₁.gauge.move (nativeOverlapInput S₀ g x) * g
    have ht : S₁.param (L x) = ψ.action t (S₀.param x) := Q.lifted x hx.2
    have htr : ψ.action (r * t⁻¹) (S₁.param (L x)) = S₁.param (f x) := by
      rw [ht,← ψ.mul,mul_assoc,inv_mul_cancel,mul_one]
      exact hr
    let k : ψ.stabilizer p₁ :=
      ⟨r * t⁻¹,S₁.transports_only (L x) (Q.lands_in hx.2) (f x) (hfT hx.1) _ htr⟩
    refine ⟨k,S₁.param_injective (hfT hx.1) (S₁.invariant k (Q.lands_in hx.2)) ?_⟩
    exact htr.symm.trans (S₁.inverse_equivariant k (L x) (Q.lands_in hx.2)).symm
  have hApply := nativeModelForm_pullback_eq_of_finite_branches
    (S₁.restrictedForm η) f L S₁.linear V S₁.disk (hU.inter Q.open_domain) S₁.disk_open
    (S₁.restrictedForm_smooth_closed η).1 (hf.mono inter_subset_left)
    (Q.smooth_lift.contDiffOn.mono inter_subset_right)
    (fun _ hx ↦ hfT hx.1) (fun _ hx ↦ Q.lands_in hx.2)
    (S₁.restrictedForm_stabilizer_invariant hμ hα) hBranch
  exact (hApply ⟨hu,Q.at_base⟩).trans (Q.restrictedForm_pullback hμ hα u Q.at_base)

/-- In particular the exact common-refinement embedding type from
the actual regular-atlas construction transports the actual local
forms. The original embedding is not rebuilt or strengthened. -/
theorem NativeDiskRefinementEmbedding.restrictedForm_pullback
    [Finite ↥(ψ.stabilizer p₁)]
    (e : NativeDiskRefinementEmbedding S₀ S₁)
    (hμ : IsMomentMap ψ η μ) (hα : ψ.IsSymplectic η) (u : K₀) (hu : u ∈ S₀.disk) :
    Form.pullback (E := K₀) e.map (S₁.restrictedForm η) u = S₀.restrictedForm η u := by
  have h := NativeSmoothOverlapDisk.restrictedForm_pullback_of_orbit_preserving
    (S₀ := S₀) (S₁ := S₁) hμ hα e.map e.map.source e.map.open_source e.source_eq.subset
    e.smooth_map.contDiffOn (fun _ hx ↦ e.target_in (e.map.map_source hx))
    (fun x hx ↦ e.orbit_preserving x (e.source_eq.subset hx))
  exact h (e.source_eq.symm.subset hu)

end CannasHarness.Smooth.Ch24FiniteSlice
