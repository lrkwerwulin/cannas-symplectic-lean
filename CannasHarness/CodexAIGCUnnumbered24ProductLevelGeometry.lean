import CannasHarness.CodexAIGCUnnumbered24ProductMoment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter

namespace CannasHarness.Smooth.Ch24ProductMoment

section Lift
variable {D G E M F Z : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace Z] [ChartedSpace F Z]

/-- A local smooth retraction onto the embedded level, expressed just in
terms of the actual inclusion and open retraction neighborhoods. -/
def HasLocalSmoothRetractions (ι : Z → M) : Prop :=
  ∀ z : Z, ∃ (U : Set M) (r : M → Z), IsOpen U ∧ ι z ∈ U ∧
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ r U ∧
    (∀ y : Z, ι y ∈ U → r (ι y) = y)

/-- An ambient smooth map landing in a level with smooth local retractions is
smooth into that level. In particular no smoothness of the lifted action
needs to be assumed separately from the level geometry. -/
theorem contMDiff_lift_of_localSmoothRetractions {ι : Z → M}
    (hr : HasLocalSmoothRetractions (E:=E) (F:=F) ι) {f : G → Z}
    (h : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ (ι ∘ f)) :
    ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,F) ∞ f := by
  intro x
  obtain ⟨U,r,hU,hUx,hrsm,hrι⟩ := hr (f x)
  have hopen : U ∈ 𝓝 ((ι ∘ f) x) := hU.mem_nhds hUx
  have hrAt := (hrsm ((ι ∘ f) x) hUx).contMDiffAt hopen
  refine (hrAt.comp x (h x)).congr_of_eventuallyEq ?_
  filter_upwards [(h x).continuousAt.eventually hopen] with y hy
  exact (hrι (f y) hy).symm
end Lift

section ResidualLift
variable {D₁ D₂ E G₁ G₂ M F : Type*}
  [NormedAddCommGroup D₁] [NormedSpace ℝ D₁]
  [NormedAddCommGroup D₂] [NormedSpace ℝ D₂]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G₁] [TopologicalSpace G₁] [ChartedSpace D₁ G₁]
  [Group G₂] [TopologicalSpace G₂] [ChartedSpace D₂ G₂]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The lifted second-factor operation on the actual zero level is smooth
if the supplied regular-level geometry has smooth local retractions.
Its ambient composite is automatically smooth, as the original action is. -/
theorem secondFactor_onLevel_smooth_of_localSmoothRetractions
    (ψ₂ : SmoothAction D₂ G₂ E M)
    {μ₁ : M → D₁ →L[ℝ] ℝ}
    (hInv : ∀ g p, μ₁ (ψ₂.action g p) = μ₁ p)
    [ChartedSpace F (ProductReductionFirstLevel μ₁)]
    (hι : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞
      (Subtype.val : ProductReductionFirstLevel μ₁ → M))
    (hr : HasLocalSmoothRetractions (E:=E) (F:=F)
      (Subtype.val : ProductReductionFirstLevel μ₁ → M)) :
    ContMDiff (𝓘(ℝ,D₂).prod 𝓘(ℝ,F)) 𝓘(ℝ,F) ∞
      (fun p : G₂ × ProductReductionFirstLevel μ₁ =>
        productReductionResidualOnLevel hInv p.1 p.2) := by
  letI : ChartedSpace (D₂ × F) (G₂ × ProductReductionFirstLevel μ₁) :=
    prodChartedSpace D₂ G₂ F (ProductReductionFirstLevel μ₁)
  rw [← modelWithCornersSelf_prod (E:=D₂) (F:=F)]
  apply contMDiff_lift_of_localSmoothRetractions hr
  rw [modelWithCornersSelf_prod (E:=D₂) (F:=F)]
  exact ψ₂.smooth.comp (contMDiff_fst.prodMk (hι.comp contMDiff_snd))

end ResidualLift

#print axioms HasLocalSmoothRetractions
#print axioms contMDiff_lift_of_localSmoothRetractions
#print axioms secondFactor_onLevel_smooth_of_localSmoothRetractions

end CannasHarness.Smooth.Ch24ProductMoment
