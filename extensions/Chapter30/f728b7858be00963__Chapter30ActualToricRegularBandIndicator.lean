import CannasHarness.Chapter30ActualToricRegularCanonicalBetaAtoms
import CannasHarness.Chapter30ActualToricAngularDualHaar

/-! Assemble the actual regular-band Borel identity, without
assuming a different reduction or density. Free single orbits
are explicit hypotheses on the actual attained original levels. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ToricConditional
open Ch30ActualPhaseCoarea Ch30ActualSliceLevelAtlas Ch30ActualCrossWindow
open Ch30ToricZeroBeta Ch30ToricAngular
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I M : Type} [Fintype I] {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
local notation "DD" => CircleProductModel I
local notation "GG" => (I→Circle)
local notation "TD" => (DD→L[ℝ]ℝ)
local notation "ER" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ER)
local notation "IT" => 𝓘(ℝ,TD)
local instance stockToricBandAtlas : ChartedSpace DD GG := standardCircleProductChartedSpace I

/-- Explicit original geometric input: every attained value in J
has one genuine free orbit of the actual group. Unattained levels
do not create an existence premise. -/
def ActualToricFreeSingleOrbitsOn
    (ψ : SmoothAction DD GG ER M) (μ : M→TD) (J : Set TD) : Prop :=
  ∀ p : M,μ p∈J→ψ.stabilizer p=⊥ ∧
    ∀ x : M,μ x=μ p→∃ g : GG,ψ.action g p=x

variable [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M] [SecondCountableTopology M]
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(CircleProductModel I→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ) (hω : ψ.IsSymplectic w)
  (c : CircleProductModel I→L[ℝ]ℝ)
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c

/-- An unattained value has empty original orbit quotient and its
canonical regular-level measure therefore has zero total mass. -/
theorem actual_toric_canonical_beta_empty_value
    (hAll : ∀ z : L,Surjective (mfderiv IE IT μ z.val : ER→L[ℝ]TD))
    (hEmpty : c∉range μ) :
    (actualCoareaOriginalRegularQuotientBeta hμ c hω hAll) univ=0 := by
  have hU : (univ:Set Q)=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro q _
    obtain ⟨z,_⟩ := (actual_coarea_original_level_class_isOpenQuotientMap hμ c).surjective q
    exact hEmpty ⟨z.val,z.property⟩
  rw [hU,measure_empty]

theorem actual_toric_canonical_beta_attained_band_value
    {J : Set TD} (hn : Fintype.card I=n) (hJ : c∈J)
    (hG : ActualToricFreeSingleOrbitsOn ψ μ J)
    (hAll : ∀ z : L,Surjective (mfderiv IE IT μ z.val : ER→L[ℝ]TD))
    (hIm : c∈range μ) :
    (actualCoareaOriginalRegularQuotientBeta hμ c hω hAll) univ=1 := by
  obtain ⟨p,hp⟩ := hIm
  let z : L := ⟨p,hp⟩
  have hp' : μ p∈J := hp.symm ▸ hJ
  obtain ⟨hf,ho⟩ := hG p hp'
  have hz : ∀ x : L,∃ g : GG,ψ.action g z.val=x.val := by
    intro x
    exact ho x.val (x.property.trans hp.symm)
  exact (actual_toric_one_free_regular_orbit_has_unit_canonical_beta hμ c hω hAll hn z hf hz).2

variable {J : Set (CircleProductModel I→L[ℝ]ℝ)}

/-- The old genuine canonical regular-band density is exactly
the indicator of the attained part of the band, including
the actual zero value on each empty level. -/
theorem actual_toric_original_regular_band_density_indicator
    (hn : Fintype.card I=n)
    (hG : ActualToricFreeSingleOrbitsOn ψ μ J)
    (hReg : μ ⁻¹' J⊆actualBookOriginalRegularPointSet (n:=n) μ) :
    actualCoareaOriginalReducedBetaBandDensity hμ hω hReg =
      (range μ ∩ J).indicator (1 : TD→ℝ≥0∞) := by
  classical
  funext y
  by_cases hy : y∈J
  · let hyReg := actual_coarea_original_band_level_jet (n:=n) y hReg hy
    rw [actualCoareaOriginalReducedBetaBandDensity,dif_pos hy]
    change actualCoareaOriginalRegularQuotientBeta hμ y hω hyReg univ=_
    by_cases hMy : y∈range μ
    · rw [actual_toric_canonical_beta_attained_band_value μ hμ hω y hn hy hG hyReg hMy]
      have hh : y∈range μ∩J := ⟨hMy,hy⟩
      exact (indicator_of_mem hh (1 : TD→ℝ≥0∞)).symm
    · rw [actual_toric_canonical_beta_empty_value μ hμ hω y hyReg hMy]
      exact (indicator_of_notMem (fun h : y∈range μ∩J=>hMy h.1) (1 : TD→ℝ≥0∞)).symm
  · rw [actualCoareaOriginalReducedBetaBandDensity,dif_neg hy]
    exact (indicator_of_notMem (fun h : y∈range μ∩J=>hy h.2) (1 : TD→ℝ≥0∞)).symm

variable [DecidableEq I] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)]
  [BorelSpace (CircleProductModel I→L[ℝ]ℝ)]

include hμ hω in
/-- Only the original Liouville source restriction above the
given Borel band appears. The right side is the very same
original phase-coarea marked dual Haar. -/
theorem actual_toric_original_regular_band_marked_DH
    (η : LiouvilleMeasure w) (hn : Fintype.card I=n)
    (hG : ActualToricFreeSingleOrbitsOn ψ μ J)
    (hJ : MeasurableSet J) (hIm : MeasurableSet (range μ))
    (hReg : μ ⁻¹' J⊆actualBookOriginalRegularPointSet (n:=n) μ) :
    Measure.map μ (η.measure.restrict (μ ⁻¹' J))=
      (actualToricMarkedDualHaar I).restrict (range μ∩J) := by
  have hm := (actual_original_regular_band_reduced_beta_measure hμ η hω hJ hReg).2
  rw [hm]
  change (actualToricMarkedDualHaar I).withDensity (actualCoareaOriginalReducedBetaBandDensity hμ hω hReg)=_
  rw [actual_toric_original_regular_band_density_indicator μ hμ hω hn hG hReg,
    withDensity_indicator_one (hIm.inter hJ)]

#print axioms ActualToricFreeSingleOrbitsOn
#print axioms actual_toric_canonical_beta_empty_value
#print axioms actual_toric_canonical_beta_attained_band_value
#print axioms actual_toric_original_regular_band_density_indicator
#print axioms actual_toric_original_regular_band_marked_DH
end CannasHarness.Smooth.Ch30ToricConditional
