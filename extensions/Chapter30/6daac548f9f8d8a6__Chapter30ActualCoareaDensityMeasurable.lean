import CannasHarness.Chapter30ActualCoareaBorelChangeOfVariables

/-! Genuine measurable coarea density. The true signed coefficient
is continuous in an original smooth chart by its stock-coordinate
Jacobian law. Pulling back through the literal Euclidean frame
shows the product of the actual phase and beta densities is
continuous on the whole selected physical parameter domain. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
open Set Function Topology TopologicalSpace Module MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ActualPhaseCoarea
open Ch30ActualCrossWindow Ch30ActualSliceLevelAtlas Ch30ActualTopWedge

section OriginalSigned
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)

/-- Continuity of the original exact signed coefficient in an arbitrary
actual smooth parameter map into one original chart. -/
theorem actual_signed_liouville_param_continuousOn
    (w : SymplecticForm ES M) (p : M) (f : ES→M) (U : Set ES) (hU : IsOpen U)
    (hf : ∀ x∈U,ContMDiffAt IS IS ∞ f x) (hChart : U⊆f ⁻¹' (chartAt ES p).source) :
    ContinuousOn (actualSignedLiouvilleInCoordinates w f) U := by
  let c := chartAt ES p
  let t := c∘f
  have ht : ContDiffOn ℝ ∞ t U := by
    intro x hx
    exact (((contMDiffOn_chart (I:=IS) (n:=∞)).contMDiffAt (c.open_source.mem_nhds (hChart hx))).comp
      x (hf x hx)).contDiffAt.contDiffWithinAt
  have hd : ContinuousOn (fun x => LinearMap.det (fderiv ℝ t x).toLinearMap) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (ht.continuousOn_fderiv_of_isOpen hU (by simp))
  have hs : ContinuousOn (actualSignedLiouvilleInChart w p∘t) U :=
    (actual_signed_liouville_chart_continuousOn w p).comp ht.continuousOn
      (fun x hx => c.map_source (hChart hx))
  exact (hd.mul hs).congr (fun x hx =>
    (actual_signed_liouville_coordinate_jacobian w p f x (hf x hx) (hChart hx)))
end OriginalSigned

variable {G D B X M : Type*} [CommGroup G]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [TopologicalSpace G] [ChartedSpace D G]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace X] [ChartedSpace B X] [IsManifold 𝓘(ℝ,B) ∞ X]
  {n : ℕ} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ, RealCoordinates (2*n)) ∞ M]
local notation "ES" => RealCoordinates (2*n)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "KS" => ActualStandardLevelCoordinates B TD

variable {ψ : SmoothAction D G (RealCoordinates (2*n)) M} (W : ActualNativeMomentWindow ψ B X)
  (P : PartialDiffeomorph 𝓘(ℝ,D) 𝓘(ℝ,D) D G ∞)
  (a : PartialDiffeomorph 𝓘(ℝ,B)
      𝓘(ℝ,(D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) X
      ((D→L[ℝ]ℝ)×ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)) ∞)
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(D→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)
  (hmul : ContMDiff ((𝓘(ℝ,D)).prod (𝓘(ℝ,D))) 𝓘(ℝ,D) ∞ (fun t : G×G => t.1*t.2))
  (hFirst : ∀ x∈a.source,(a x).1=W.moment μ x)
  {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (b : Basis I ℝ D) (d : Basis J ℝ (ActualStandardLevelCoordinates B (D→L[ℝ]ℝ)))

def actualCoareaJointDensity (v : D×(TD×KS)) : ℝ≥0∞ :=
  actualCoareaPhaseCoordinateDensity P hmul v.1 *
    actualCoareaReducedCoordinateDensity W a μ hμ hmul hFirst d v.2

theorem actual_coarea_reduced_coordinate_density_ne_top (y : TD×KS) :
    actualCoareaReducedCoordinateDensity W a μ hμ hmul hFirst d y ≠ (∞ : ℝ≥0∞) := by
  unfold actualCoareaReducedCoordinateDensity
  split
  · exact ENNReal.ofReal_ne_top
  · exact ENNReal.zero_ne_top

theorem actual_coarea_joint_density_from_signed
    (hω : ψ.IsSymplectic w) (k : Fin (2*n) ≃ ActualCoareaSlot I J) (x : ES)
    (hx : actualCoareaEuclideanFrame b d k x∈actualCoareaProductDomain P a) :
    ENNReal.ofReal |actualSignedLiouvilleInCoordinates w (actualCoareaFlatParam W P a b d k) x| =
      actualCoareaJointDensity W P a μ hμ hmul hFirst d (actualCoareaEuclideanFrame b d k x) := by
  rw [actual_coarea_flat_param_signed_density W P a μ hμ hmul hFirst b d hω k x hx,
    ENNReal.ofReal_mul (abs_nonneg _)]
  unfold actualCoareaJointDensity actualCoareaPhaseCoordinateDensity actualCoareaReducedCoordinateDensity
  rw [dif_pos hx.1,dif_pos hx.2]

include b in
theorem actual_coarea_joint_density_continuousOn
    (hω : ψ.IsSymplectic w) (k : Fin (2*n) ≃ ActualCoareaSlot I J)
    (p : M) (O : Set (D×(TD×KS))) (hO : IsOpen O)
    (hDom : O⊆actualCoareaProductDomain P a)
    (hStock : O⊆(actualCoareaProductParam W P a) ⁻¹' (chartAt ES p).source) :
    ContinuousOn (actualCoareaJointDensity W P a μ hμ hmul hFirst d) O := by
  let e := actualCoareaEuclideanFrame b d k
  let f := actualCoareaFlatParam W P a b d k
  let V := e ⁻¹' O
  have hV : IsOpen V := hO.preimage e.continuous
  have hc : ContinuousOn (actualSignedLiouvilleInCoordinates w f) V :=
    actual_signed_liouville_param_continuousOn w p f V hV
      (fun x hx=>actual_coarea_flat_param_smoothAt W P a b d k x (hDom hx))
      (fun x hx=>hStock hx)
  have heV : MapsTo e.symm O V := by
    intro v hv
    change e (e.symm v)∈O
    rwa [e.apply_symm_apply]
  let g : ES→ℝ≥0∞ := fun x=>ENNReal.ofReal |actualSignedLiouvilleInCoordinates w f x|
  have hg : ContinuousOn g V := ENNReal.continuous_ofReal.comp_continuousOn hc.abs
  refine (hg.comp e.symm.continuous.continuousOn heV).congr (fun v hv => ?_)
  exact ((actual_coarea_joint_density_from_signed W P a μ hμ hmul hFirst b d hω k (e.symm v)
    (hDom (heV hv))).trans (congrArg (actualCoareaJointDensity W P a μ hμ hmul hFirst d)
      (e.apply_symm_apply v))).symm

variable [MeasurableSpace D] [BorelSpace D] [MeasurableSpace (D→L[ℝ]ℝ)] [BorelSpace (D→L[ℝ]ℝ)]

include b in
theorem actual_coarea_joint_density_borel_indicator
    (hω : ψ.IsSymplectic w) (k : Fin (2*n) ≃ ActualCoareaSlot I J)
    (p : M) (O : Set (D×(TD×KS))) (hO : IsOpen O)
    (hDom : O⊆actualCoareaProductDomain P a)
    (hStock : O⊆(actualCoareaProductParam W P a) ⁻¹' (chartAt ES p).source)
    (U : Set (D×(TD×KS))) (hU : MeasurableSet U) (hUO : U⊆O) :
    Measurable (U.indicator (actualCoareaJointDensity W P a μ hμ hmul hFirst d)) := by
  classical
  letI : ProperSpace D := FiniteDimensional.proper ℝ D
  letI : ProperSpace TD := FiniteDimensional.proper ℝ TD
  exact ((actual_coarea_joint_density_continuousOn W P a μ hμ hmul hFirst b d hω k p O hO hDom
    hStock).mono hUO).measurable_piecewise continuousOn_const hU

#print axioms actual_signed_liouville_param_continuousOn
#print axioms actual_coarea_reduced_coordinate_density_ne_top
#print axioms actual_coarea_joint_density_from_signed
#print axioms actual_coarea_joint_density_continuousOn
#print axioms actual_coarea_joint_density_borel_indicator
end CannasHarness.Smooth.Ch30ActualPhaseCoarea
