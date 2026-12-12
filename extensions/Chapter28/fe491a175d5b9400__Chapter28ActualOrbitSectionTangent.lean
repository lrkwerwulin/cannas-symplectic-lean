import CannasHarness.Chapter28ActualOrbitLocalFactorization

/-! The actual local section constructed by the native rank-fiber
argument is a genuine immersion of exactly the original orbit tangent.
No injectivity of the full G-orbit differential is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOrbitSectionTangent
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitLocalFactorization
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,D)
variable (ψ : SmoothAction D G E M) (p : M) (Q : ActualOrbitLocalFactorization ψ p)

def orbitSection (a : Q.parameter) : M := ψ.action (Q.sectionMap a) p

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem orbitSection_center : orbitSection ψ p Q Q.center = p := by
  unfold orbitSection
  rw [Q.section_center,ψ.one]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem orbitSection_smooth :
    ContMDiffOn 𝓘(ℝ,Q.parameter) I ∞ (orbitSection ψ p Q) Q.parameterDomain :=
  (ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)).comp_contMDiffOn Q.section_smooth

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] in
/-- Both assertions are derived from the actual smooth readout/lift and
actual original orbit factorization. This is not merely rank equality. -/
theorem orbitSection_native_immersion_and_range :
    Function.Injective (mfderiv 𝓘(ℝ,Q.parameter) I (orbitSection ψ p Q) Q.center) ∧
      (mfderiv 𝓘(ℝ,Q.parameter) I (orbitSection ψ p Q) Q.center).range =
        (mfderiv J I (fun g : G ↦ ψ.action g p) 1).range := by
  let o : G → M := fun g ↦ ψ.action g p
  let a := orbitSection ψ p Q
  let r : M → Q.parameter := fun q ↦ Q.targetReadout (chartAt E p q)
  let S : Q.parameter →L[ℝ] E := mfderiv 𝓘(ℝ,Q.parameter) I a Q.center
  let ξ : D →L[ℝ] E := mfderiv J I o 1
  have ho : ContMDiff J I ∞ o := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have ha := (orbitSection_smooth ψ p Q Q.center Q.parameters_center).contMDiffAt
    (Q.parameters_open.mem_nhds Q.parameters_center)
  have hs := (Q.section_smooth Q.center Q.parameters_center).contMDiffAt
    (Q.parameters_open.mem_nhds Q.parameters_center)
  have hw := (Q.readout_smooth 1 Q.domain_one).contMDiffAt (Q.domain_open.mem_nhds Q.domain_one)
  have hpChart := mem_chart_source E p
  have hr : MDifferentiableAt I 𝓘(ℝ,Q.parameter) r p :=
    Q.targetReadout.differentiableAt.mdifferentiableAt.comp p ((mdifferentiable_chart p).mdifferentiableAt hpChart)
  have hRead : (r ∘ a) =ᶠ[𝓝 Q.center] (id : Q.parameter → Q.parameter) := by
    filter_upwards [Q.parameters_open.mem_nhds Q.parameters_center] with z hz
    change Q.targetReadout (chartAt E p (ψ.action (Q.sectionMap z) p)) = z
    rw [← Q.readout_formula (Q.sectionMap z) (Q.section_maps hz)]
    exact Q.readout_section z hz
  have haCenter : a Q.center = p := orbitSection_center ψ p Q
  have hComp := mfderiv_comp Q.center
    (show MDifferentiableAt I 𝓘(ℝ,Q.parameter) r (a Q.center) from by
      rw [haCenter]; exact hr) (ha.mdifferentiableAt (by simp))
  change (mfderiv 𝓘(ℝ,Q.parameter) 𝓘(ℝ,Q.parameter) (r ∘ a) Q.center : Q.parameter →L[ℝ] Q.parameter) =
    (mfderiv I 𝓘(ℝ,Q.parameter) r (a Q.center) : E →L[ℝ] Q.parameter).comp S at hComp
  erw [hRead.mfderiv_eq,mfderiv_id,haCenter] at hComp
  have hLeft : (mfderiv I 𝓘(ℝ,Q.parameter) r p : E →L[ℝ] Q.parameter).comp S =
      ContinuousLinearMap.id ℝ Q.parameter := hComp.symm
  have hInj : Function.Injective S := by
    apply Function.LeftInverse.injective (g := (mfderiv I 𝓘(ℝ,Q.parameter) r p : E →L[ℝ] Q.parameter))
    intro z
    exact congrArg (fun L : Q.parameter →L[ℝ] Q.parameter ↦ L z) hLeft
  have hSComp := mfderiv_comp Q.center
    (show MDifferentiableAt J I o (Q.sectionMap Q.center) from by rw [Q.section_center]; exact ho.mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp))
  rw [Q.section_center] at hSComp
  change S = ξ.comp (mfderiv 𝓘(ℝ,Q.parameter) J Q.sectionMap Q.center : Q.parameter →L[ℝ] D) at hSComp
  have hFact : o =ᶠ[𝓝 (1 : G)] (a ∘ Q.readout) :=
    Filter.eventuallyEq_of_mem (Q.domain_open.mem_nhds Q.domain_one) Q.orbit_factor
  have hξComp := mfderiv_comp (1 : G)
    (show MDifferentiableAt 𝓘(ℝ,Q.parameter) I a (Q.readout 1) from by rw [Q.readout_one]; exact ha.mdifferentiableAt (by simp))
    (hw.mdifferentiableAt (by simp))
  rw [← hFact.mfderiv_eq,Q.readout_one] at hξComp
  change ξ = S.comp (mfderiv J 𝓘(ℝ,Q.parameter) Q.readout 1 : D →L[ℝ] Q.parameter) at hξComp
  refine ⟨hInj,?_⟩
  change S.range = ξ.range
  apply le_antisymm
  · rw [hSComp]
    exact LinearMap.range_comp_le_range
      (mfderiv 𝓘(ℝ,Q.parameter) J Q.sectionMap Q.center).toLinearMap ξ.toLinearMap
  · rw [hξComp]
    exact LinearMap.range_comp_le_range (mfderiv J 𝓘(ℝ,Q.parameter) Q.readout 1).toLinearMap S.toLinearMap

end CannasHarness.Chapter28ActualOrbitSectionTangent
