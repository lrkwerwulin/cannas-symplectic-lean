import CannasHarness.Chapter30ActualToricRegularBandIndicator
import CannasHarness.Chapter30ActualProperDHCriticalValues

/-! True whole-source and whole-marked-DH identities from the
actual regular band. Target Haar-null and source Liouville-null
are used for distinct measure restrictions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ToricConditional
open Ch30CriticalTarget Ch30ActualAffineSupport Ch30ActualPhaseCoarea Ch30ToricAngular
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I M : Type} [Fintype I] {n : ℕ}
  [TopologicalSpace M] [T2Space M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "DD" => CircleProductModel I
local notation "GG" => (I→Circle)
local notation "TD" => (DD→L[ℝ]ℝ)
local notation "ER" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ER)
local notation "IT" => 𝓘(ℝ,TD)
local instance stockToricProperAtlas : ChartedSpace DD GG := standardCircleProductChartedSpace I
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(CircleProductModel I→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)
local notation "C" => actualMomentCriticalValueSet (E:=ER) μ
local notation "J" => (actualMomentCriticalValueSet (E:=ER) μ)ᶜ

omit [T2Space M] [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] in
theorem actual_toric_original_kernel_finite_of_effective
    (hEff : ∀ g : GG,(∀ p : M,ψ.action g p=p)→g=1) :
    Finite (actualGlobalSmoothActionKernel ψ) := by
  have h : actualGlobalSmoothActionKernel ψ=⊥ := by
    apply le_antisymm _ bot_le
    intro g hg
    exact Subgroup.mem_bot.mpr (hEff g ((actual_mem_global_smooth_action_kernel ψ g).mp hg))
  rw [h]
  infer_instance

omit [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M] in
theorem actual_toric_original_regular_value_band_regular_preimage :
    μ ⁻¹' J⊆actualBookOriginalRegularPointSet (n:=n) μ := by
  intro p hp
  change Surjective (mfderiv IE IT μ p : ER→L[ℝ]TD)
  by_contra hn
  exact hp ⟨p,hn,rfl⟩

variable [Nonempty M] [PreconnectedSpace M] [SecondCountableTopology M] [DecidableEq I]
  [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)] [BorelSpace (CircleProductModel I→L[ℝ]ℝ)]

include hμ in
/-- The actual source Liouville measure can be restricted to the
inverse image of the actual regular VALUE set only after its
critical-value preimage receives zero mass in the original measure. -/
theorem actual_toric_proper_finite_kernel_Liouville_regular_value_source
    (η : LiouvilleMeasure w) (hP : IsProperMap μ)
    (hFin : Finite (actualGlobalSmoothActionKernel ψ)) :
    η.measure.restrict (μ ⁻¹' J)=η.measure := by
  let nuMark := actualToricMarkedDualHaar I
  have hC : IsClosed C := actual_proper_moment_critical_value_set_closed μ hμ.smooth hP
  have hD : duistermaatHeckmanMeasure η μ C=0 :=
    (actual_original_proper_liouville_DH_critical_values_null_iff_finite_kernel
      ψ w η μ hμ hP nuMark).mpr hFin
  have hZ : η.measure (μ ⁻¹' C)=0 :=
    (Measure.map_apply (μ:=η.measure) hμ.smooth.continuous.measurable hC.measurableSet).symm.trans hD
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  change η.measure ((μ ⁻¹' J)ᶜ)=0
  rw [←Set.preimage_compl,compl_compl]
  exact hZ

include hμ in
/-- Entire marked original DH measure, not just its restriction
to a supplied local chamber. Compactness may be replaced by
properness; effectivity is used only through the finite kernel. -/
theorem actual_toric_proper_original_whole_marked_DH
    (η : LiouvilleMeasure w) (hω : ψ.IsSymplectic w) (hn : Fintype.card I=n)
    (hP : IsProperMap μ) (hFin : Finite (actualGlobalSmoothActionKernel ψ))
    (hG : ActualToricFreeSingleOrbitsOn ψ μ J) :
    duistermaatHeckmanMeasure η μ=
      (actualToricMarkedDualHaar I).restrict (range μ) := by
  let nuMark := actualToricMarkedDualHaar I
  have hC : IsClosed C := actual_proper_moment_critical_value_set_closed μ hμ.smooth hP
  have hJ : MeasurableSet J := hC.measurableSet.compl
  have hIm : MeasurableSet (range μ) := hP.isClosedMap.isClosed_range.measurableSet
  have hM := actual_toric_original_regular_band_marked_DH μ hμ hω η hn hG hJ hIm
    (actual_toric_original_regular_value_band_regular_preimage (n:=n) μ)
  rw [actual_toric_proper_finite_kernel_Liouville_regular_value_source μ hμ η hP hFin] at hM
  change duistermaatHeckmanMeasure η μ=nuMark.restrict (range μ∩J) at hM
  have hT : nuMark C=0 :=
    actual_original_moment_critical_values_haar_null ψ w μ hμ nuMark
  have hTJ : nuMark.restrict J=nuMark := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    change nuMark (Jᶜ)=0
    rw [compl_compl]
    exact hT
  rw [hM,←Measure.restrict_restrict hIm,hTJ]

#print axioms actual_toric_original_kernel_finite_of_effective
#print axioms actual_toric_original_regular_value_band_regular_preimage
#print axioms actual_toric_proper_finite_kernel_Liouville_regular_value_source
#print axioms actual_toric_proper_original_whole_marked_DH
end CannasHarness.Smooth.Ch30ToricConditional
