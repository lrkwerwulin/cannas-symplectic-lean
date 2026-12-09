import CannasHarness.NativeLocalHaarDerivative
import Mathlib.Analysis.Calculus.ContDiff.Basic

noncomputable section
open Set MeasureTheory

namespace CannasHarness.NativeSmoothHaarChart

variable {E P V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Restrict the total derivative to the spatial factor. -/
def spatialDerivative (F : E × P → V) (q : E × P) : E →L[ℝ] V :=
  (fderiv ℝ F q).comp (ContinuousLinearMap.inl ℝ E P)

theorem hasFDerivAt_spatialSlice {F : E × P → V} {q : E × P}
    (h : DifferentiableAt ℝ F q) :
    HasFDerivAt (fun x => F (x,q.2)) (spatialDerivative F q) q.1 := by
  exact h.hasFDerivAt.comp q.1 (hasFDerivAt_prodMk_left q.1 q.2)

theorem continuousOn_spatialDerivative {F : E × P → V} {U : Set (E × P)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) :
    ContinuousOn (spatialDerivative F) U := by
  exact (hF.continuousOn_fderiv_of_isOpen hU le_rfl).clm_comp continuousOn_const

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [CompleteSpace E]

/-- Single-chart form of the Haar derivative identity. The parameter map from
the compact stabilizer into the smooth ambient group chart need only be
continuous. Smoothness is used before restricting to the subgroup. -/
theorem weighted_average_of_smooth_chart
    (ρ : G →* (E ≃L[ℝ] E))
    (hρ : Continuous fun g => (ρ g).toContinuousLinearMap)
    (coordinate : G → P) (hcoordinate : Continuous coordinate)
    (F : E × P → E) (μ : Measure G) [IsFiniteMeasure μ] (hmass : μ univ = 1)
    {U : Set E} {O : Set (E × P)}
    (hU : IsOpen U) (hO : IsOpen O) (hF : ContDiffOn ℝ 1 F O)
    (hsub : ∀ x ∈ U, ∀ g : G, (x,coordinate g) ∈ O)
    {z : E} (hz : z ∈ U)
    (hcenter : ∀ g : G,
      spatialDerivative F (z, coordinate g) = (ρ g⁻¹).toContinuousLinearMap) :
    HasFDerivAt (fun x => ∫ g, ρ g (F (x,coordinate g)) ∂μ)
      (ContinuousLinearMap.id ℝ E) z := by
  let j : E × G → E × P := fun q => (q.1, coordinate q.2)
  have hj : Continuous j := continuous_fst.prodMk (hcoordinate.comp continuous_snd)
  have hjo : MapsTo j (U ×ˢ (univ : Set G)) O := fun q hq => hsub q.1 hq.1 q.2
  apply NativeLocalHaarDerivative.weighted_average_hasFDerivAt_id_on_open_product
    ρ hρ (F ∘ j) (spatialDerivative F ∘ j) μ hmass hU hz
  · exact hF.continuousOn.comp hj.continuousOn hjo
  · exact (continuousOn_spatialDerivative hO hF).comp hj.continuousOn hjo
  · intro x hx g
    have hm := hsub x hx g
    exact hasFDerivAt_spatialSlice
      ((hF.differentiableOn (by decide) _ hm).differentiableAt (hO.mem_nhds hm))
  · exact hcenter

end CannasHarness.NativeSmoothHaarChart
