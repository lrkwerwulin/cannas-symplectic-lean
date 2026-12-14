import CannasHarness.Chapter30ActualNormalizedPencilOrientation
import CannasHarness.Chapter30ActualOriginalArbitraryDimensionalReducedVolume

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000
noncomputable section
open scoped ContDiff Manifold
open Set Manifold MeasureTheory
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30NativeVolume CannasHarness.Smooth.Ch30ActualTopWedge

namespace IndependentGate
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace (RealCoordinates 4) Q]
  [IsManifold 𝓘(ℝ,RealCoordinates 4) ∞ Q]
local notation "E₄" => RealCoordinates 4
local notation "I₄" => 𝓘(ℝ,E₄)

theorem literal_non_surface_orientation_from_other_endpoint
    (w : SymplecticForm E₄ Q) (F : Icc (0:ℝ) 1→SymplecticForm E₄ Q) (q : Q)
    (hc : ∀ v : Fin 2→E₄, Continuous (fun t=> (F t).form q v))
    (a b : Icc (0:ℝ) 1)
    (hb : 0<actualOrientedTopRatio (n:=2) w (actualOriginalSmoothSymplecticVolume (n:=2) (F b)) q) :
    0<actualOrientedTopRatio (n:=2) w (actualOriginalSmoothSymplecticVolume (n:=2) (F a)) q := by
  letI : PreconnectedSpace (Icc (0:ℝ) 1) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact actual_native_positive_orientation_of_connected_eval_family (n:=2) w F q hc b hb a

variable [MeasurableSpace Q] [BorelSpace Q] [LindelofSpace Q]

omit [LindelofSpace Q] in
theorem literal_non_surface_signed_normalized_mass
    (w B : SymplecticForm E₄ Q) (η : LiouvilleMeasure (n:=2) w)
    (h : ∀ q,0≤actualOrientedTopRatio (n:=2) w (actualOriginalSmoothSymplecticVolume (n:=2) B) q) :
    ((actualNativeReweightedLiouville (n:=2) w B η).measure univ).toReal =
      ∫ x,actualOrientedTopRatio (n:=2) w (actualOriginalSmoothSymplecticVolume (n:=2) B) x ∂η.measure :=
  actual_reweighted_liouville_total_mass_signed (n:=2) w B η h

theorem literal_non_surface_actual_transported_mass
    (w B : SymplecticForm E₄ Q) (η : LiouvilleMeasure (n:=2) w) (ν : LiouvilleMeasure (n:=2) B)
    (F : Q ≃ₘ⟮I₄,I₄⟯ Q)
    (h : ∀ q,0≤actualOrientedTopRatio (n:=2) w
      (Form.pullback F (actualOriginalSmoothSymplecticVolume (n:=2) B)) q) :
    (∫ x,actualOrientedTopRatio (n:=2) w
      (Form.pullback F (actualOriginalSmoothSymplecticVolume (n:=2) B)) x ∂η.measure) =
      (ν.measure univ).toReal :=
  actual_oriented_top_integral_eq_transported_liouville (n:=2) w B η ν F h

#print axioms literal_non_surface_orientation_from_other_endpoint
#print axioms literal_non_surface_signed_normalized_mass
#print axioms literal_non_surface_actual_transported_mass

section Literal
open Ch30BookCircle Ch30NativeChern Ch30ActualBasicBand Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K : Type} [Fintype K] [Unique K] {M : Type}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*3)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*3)) ∞ M] [T2Space M] [SecondCountableTopology M]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "EM" => RealCoordinates (2*3)
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension K 3)

example : actualFreeReducedHalfDimension K 3=2 := by
  simp [actualFreeReducedHalfDimension,CircleProductModel,Module.finrank_pi_fintype,
    Fintype.card_unique]
local instance literalActualSixDimensionalVolumeCharts : ChartedSpace D G := standardCircleProductChartedSpace K

variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*3)) M}
  {w : SymplecticForm (RealCoordinates (2*3)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)
  (hω : ψ.IsSymplectic w)
  (hFree : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)

local notation "rOK" => actual_rank_one_original_free_reference_moment_regular hμ c hFree
local notation "Q0" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "Curv" => BookNativeStockWeightedReferenceCurvature
  (actualRankOneOriginalReferenceStockAtlas hμ c rOK hω hFree)
local notation "CFlow" => ActualTubeStockCompleteFlow ψ (actualRankOneOriginalCenteredClock μ c)
local notation:max "Clock(" C ")" => BookNativeMomentClock (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C:CFlow)))
local notation:max "level(" t ")" => Homeomorph.symm (actualRankOneOriginalCenteredDual c) (t : ℝ)
local notation:max "rankAt(" C "," t ")" => actual_rank_one_proper_flow_layer_rank hμ c C t
local notation:max "freeAt(" C "," t ")" => actual_original_rank_one_flow_layer_free hμ c hFree C t

/-- Literal fixed-level integrals on the original six-dimensional
ambient action, from the original proper/free input alone. -/
theorem literal_actual_six_dimensional_original_fixed_level_volume (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    letI : MeasurableSpace Q0 := borel Q0
    letI : BorelSpace Q0 := ⟨rfl⟩
    let W0 := actualFreeOriginalReducedSymplectic hμ c hω rOK hFree
    let η0 := actualFreeOriginalReducedLiouville hμ c hω rOK hFree
    ∃ (C : CFlow) (K0 : Curv) (ε : ℝ), 0<ε ∧ ε<C.bump.rIn ∧
      ∀ (t : Clock(C)), |t.val|<ε →
        let a := level(t.val)
        letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
        letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
        letI : MeasurableSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := borel _
        letI : BorelSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := ⟨rfl⟩
        let Wt := actualFreeOriginalReducedSymplectic hμ a hω rankAt(C,t) freeAt(C,t)
        let ηt := actualFreeOriginalReducedLiouville hμ a hω rankAt(C,t) freeAt(C,t)
        ∃ hA : (W0.form-t.val • K0.beta).IsSymplectic,
          let A : SymplecticForm EF Q0 := ⟨W0.form-t.val • K0.beta,hA⟩
          actualOrientedTopIntegral Wt ηt (actualOriginalSmoothSymplecticVolume Wt) =
            actualOrientedTopIntegral W0 η0 (actualOriginalSmoothSymplecticVolume A) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  letI : MeasurableSpace Q0 := borel Q0
  letI : BorelSpace Q0 := ⟨rfl⟩
  obtain ⟨C,K0,ε,hε,hr,hV⟩ :=
    exists_actual_original_rank_one_reduced_affine_power_volume hμ c hω hFree hP
  refine ⟨C,K0,ε,hε,hr,?_⟩
  intro t ht
  let a := level(t.val)
  let N := ActualOriginalLiteralMomentOrbitSpace μ hμ a
  letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
  letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
  letI : MeasurableSpace N := borel N
  letI : BorelSpace N := ⟨rfl⟩
  obtain ⟨hA,_Ψ,_hY,hEq⟩ := hV t ht
  refine ⟨hA,?_⟩
  rw [actual_oriented_top_integral_reference]
  exact hEq

#print axioms literal_actual_six_dimensional_original_fixed_level_volume
end Literal
end IndependentGate
