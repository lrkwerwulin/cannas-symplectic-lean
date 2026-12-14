import CannasHarness.Chapter30ActualToricProperMarkedDH

/-! Use the true original angle coordinates, whose curvature-free
Haar factor has already been verified, on the exact original
toric DH measure under the stated free-single-orbit condition. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ToricConditional
open Ch30ToricAngular Ch30CriticalTarget Ch30ActualAffineSupport
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I M : Type} [Fintype I] [DecidableEq I] {n : ℕ}
  [TopologicalSpace M] [T2Space M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "DD" => CircleProductModel I
local notation "GG" => (I→Circle)
local notation "TD" => (DD→L[ℝ]ℝ)
local notation "ER" => RealCoordinates (2*n)
local notation "VR" => (I→ℝ)
local notation "κ" => actualToricBookAngleScale
local instance stockToricAngularBorelAtlas : ChartedSpace DD GG := standardCircleProductChartedSpace I

/-- Same native moment map, with its values evaluated on
the original angular Lie-algebra basis. -/
def actualToricOriginalAngularMoment (μ : M→TD) : M→VR :=
  actualToricAngularDualCoordinates ∘ μ

variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(CircleProductModel I→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ) (hω : ψ.IsSymplectic w)
local notation "J" => (actualMomentCriticalValueSet (E:=ER) μ)ᶜ
local notation "ΔA" => range (actualToricOriginalAngularMoment μ)

variable [Nonempty M] [PreconnectedSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)] [BorelSpace (CircleProductModel I→L[ℝ]ℝ)]

include hμ hω in
/-- Conditional completion of the actual Borel measure
calculation. The only additional geometric condition is on
the original attained regular levels, not on the measure. -/
theorem actual_toric_proper_original_angular_DH_Borel
    (η : LiouvilleMeasure w) (hn : Fintype.card I=n) (hP : IsProperMap μ)
    (hFin : Finite (actualGlobalSmoothActionKernel ψ))
    (hG : ActualToricFreeSingleOrbitsOn ψ μ J) :
    duistermaatHeckmanMeasure η (actualToricOriginalAngularMoment μ) =
      ENNReal.ofReal (κ^n) • (volume : Measure VR).restrict ΔA := by
  let e := actualToricAngularDualCoordinates (I:=I)
  let R := range μ
  let nuMark := actualToricMarkedDualHaar I
  have hR : MeasurableSet R := hP.isClosedMap.isClosed_range.measurableSet
  have hA : MeasurableSet (e '' R) :=
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hR
  have hE : e ⁻¹'(e '' R)=R := e.injective.preimage_image R
  have hRA : ΔA=e '' R := (Set.range_comp e μ)
  have h0 := actual_toric_proper_original_whole_marked_DH μ hμ η hω hn hP hFin hG
  change Measure.map (e ∘ μ) η.measure=_
  rw [←Measure.map_map e.continuous.measurable hμ.smooth.continuous.measurable]
  change Measure.map e (duistermaatHeckmanMeasure η μ)=_
  rw [h0]
  change Measure.map e (nuMark.restrict R)=_
  rw [←hE,←Measure.restrict_map e.continuous.measurable hA,
    actual_toric_angular_dual_haar_to_volume,Measure.restrict_smul,hn,hRA]

include hμ hω in
theorem actual_toric_proper_original_angular_mass_each_Borel
    (η : LiouvilleMeasure w) (hn : Fintype.card I=n) (hP : IsProperMap μ)
    (hFin : Finite (actualGlobalSmoothActionKernel ψ))
    (hG : ActualToricFreeSingleOrbitsOn ψ μ J) (A : Set VR) (hA : MeasurableSet A) :
    η.measure ((actualToricOriginalAngularMoment μ) ⁻¹' A) =
      ENNReal.ofReal (κ^n) * (volume : Measure VR) (A∩ΔA) := by
  have hf : Measurable (actualToricOriginalAngularMoment μ) :=
    (actualToricAngularDualCoordinates (I:=I)).continuous.measurable.comp hμ.smooth.continuous.measurable
  rw [←Measure.map_apply hf hA]
  change duistermaatHeckmanMeasure η (actualToricOriginalAngularMoment μ) A=_
  rw [actual_toric_proper_original_angular_DH_Borel μ hμ hω η hn hP hFin hG,
    Measure.smul_apply,Measure.restrict_apply hA,smul_eq_mul]

variable [CompactSpace M]

include hμ hω in
/-- For an actual compact effective source, no separate finite
source-mass or properness hypothesis is added. The output is
the real symplectic volume and the real angular-image volume. -/
theorem actual_toric_compact_effective_original_angular_volume
    (η : LiouvilleMeasure w) (hn : Fintype.card I=n)
    (hEff : ∀ g : GG,(∀ p : M,ψ.action g p=p)→g=1)
    (hG : ActualToricFreeSingleOrbitsOn ψ μ J) :
    η.measure univ < (⊤:ℝ≥0∞) ∧ (η.measure univ).toReal =
      κ^n * ((volume : Measure VR) ΔA).toReal := by
  have hP := hμ.smooth.continuous.isProperMap
  have hFin := actual_toric_original_kernel_finite_of_effective (ψ:=ψ) hEff
  have hV := actual_toric_proper_original_angular_mass_each_Borel μ hμ hω η hn hP hFin hG univ
    MeasurableSet.univ
  rw [preimage_univ,univ_inter] at hV
  have hC : IsCompact ΔA :=
    isCompact_range ((actualToricAngularDualCoordinates (I:=I)).continuous.comp hμ.smooth.continuous)
  have hLt : (volume : Measure VR) ΔA<(⊤:ℝ≥0∞) := hC.measure_lt_top
  refine ⟨?_,?_⟩
  · rw [hV]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLt
  · rw [hV,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg actual_toric_book_angle_scale_pos.le _)]

#print axioms actualToricOriginalAngularMoment
#print axioms actual_toric_proper_original_angular_DH_Borel
#print axioms actual_toric_proper_original_angular_mass_each_Borel
#print axioms actual_toric_compact_effective_original_angular_volume
end CannasHarness.Smooth.Ch30ToricConditional
