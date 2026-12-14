import CannasHarness.Chapter30ActualReferenceAffineCurvatureChoiceMoser
import CannasHarness.Chapter30ActualOriginalPrescribedConnectionVolume

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
noncomputable section
open scoped ContDiff Manifold
open Set Manifold MeasureTheory
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30NativeVolume CannasHarness.Smooth.Ch30ActualTopWedge
open CannasHarness.Smooth.Ch30ActualBasicBand

namespace IndependentGate

section Affine
variable {Q : Type} [TopologicalSpace Q] [ChartedSpace (RealCoordinates 4) Q]
  [IsManifold 𝓘(ℝ,RealCoordinates 4) ∞ Q]
local notation "E₄" => RealCoordinates 4
local notation "I₄" => 𝓘(ℝ,E₄)

theorem literal_oriented_reduced_four_volume
    (w : SymplecticForm E₄ Q) (β : Form E₄ Q 2)
    {ε : ℝ} (hε : 0<ε) (h : ∀ t : ℝ,|t|<ε → (w.form-t • β).IsSymplectic)
    (t : ℝ) (ht : |t|<ε) (q : Q) :
    0<actualOrientedTopRatio (n:=2) w
      (actualOriginalSmoothSymplecticVolume (n:=2)
        (⟨w.form-t • β,h t ht⟩ : SymplecticForm E₄ Q)) q :=
  actual_native_affine_curvature_orientation_on_small_clock (m:=2) w β hε h t ht q

variable [T2Space Q] [CompactSpace Q]

theorem literal_native_exact_reduced_curvature_comparison
    (w : SymplecticForm E₄ Q) (β β' : Form E₄ Q 2)
    (hS : β'.IsSmooth) (hC : β'.IsClosed) (θ : Form E₄ Q 1) (hθ : θ.IsSmooth)
    (h : β'=β+Form.exteriorDerivative θ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ t : ℝ, |t|<ε →
      (w.form-t • β).IsSymplectic ∧ (w.form-t • β').IsSymplectic ∧
      ∃ f : Q ≃ₘ⟮I₄,I₄⟯ Q,Form.pullback f (w.form-t • β)=w.form-t • β' := by
  have hD : β'-β=Form.exteriorDerivative θ := by rw [h]; abel
  obtain ⟨ε,hε,_,hAff⟩ := exists_actual_native_curvature_choice_affine_moser (m:=2)
    w β β' hS hC θ hθ hD
  refine ⟨ε,hε,?_⟩
  intro t ht
  obtain ⟨h₀,h₁,f,hf⟩ := hAff t ht
  exact ⟨h₀,h₁,f,hf⟩

#print axioms literal_oriented_reduced_four_volume
#print axioms literal_native_exact_reduced_curvature_comparison
end Affine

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
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "EM" => RealCoordinates (2*3)
local notation "EL" => ActualStandardLevelCoordinates EM TD
local notation "IL" => 𝓘(ℝ,EL)
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension K 3)

local instance literalPrescribedSixDimensionalVolumeCharts : ChartedSpace D G := standardCircleProductChartedSpace K

variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*3)) M}
  {w : SymplecticForm (RealCoordinates (2*3)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ) (c : CircleProductModel K→L[ℝ]ℝ)
  (hω : ψ.IsSymplectic w)
  (hFree : ∀ z : ActualNativeFixedLevel μ c,ψ.stabilizer z.val=⊥)

local notation "rOK" => actual_rank_one_original_free_reference_moment_regular hμ c hFree
local notation "Q0" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "Z" => ActualNativeFixedLevel μ c
local notation "actP" => actualRankOneOriginalReferenceStockAction hμ c rOK
local notation "π" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
local notation "CFlow" => ActualTubeStockCompleteFlow ψ (actualRankOneOriginalCenteredClock μ c)
local notation:max "Clock(" C ")" => BookNativeMomentClock (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C:CFlow)))
local notation:max "level(" t ")" => Homeomorph.symm (actualRankOneOriginalCenteredDual c) (t : ℝ)
local notation:max "rankAt(" C "," t ")" => actual_rank_one_proper_flow_layer_rank hμ c C t
local notation:max "freeAt(" C "," t ")" => actual_original_rank_one_flow_layer_free hμ c hFree C t

/-- Literal prescribed-connection integrals on the true original
six-dimensional ambient action with a four-dimensional reduction. -/
theorem literal_actual_prescribed_six_dimensional_fixed_level_volume (hP : IsProperMap μ) :
    letI := actualOriginalRegularLevelChartedSpace hμ c rOK
    letI := actual_original_regular_level_isManifold hμ c rOK
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
    letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
    letI : MeasurableSpace Q0 := borel Q0
    letI : BorelSpace Q0 := ⟨rfl⟩
    let W0 := actualFreeOriginalReducedSymplectic hμ c hω rOK hFree
    let η0 := actualFreeOriginalReducedLiouville hμ c hω rOK hFree
    ∀ (α : Form EL Z 1), α.IsSmooth →
      (∀ (g : Circle) (p : Z) (v : EL),Form.eval₁ α ((actP).action g p)
        ((show EL→L[ℝ]EL from mfderiv IL IL ((actP).action g) p) v)=Form.eval₁ α p v) →
      (∀ p : Z,Form.eval₁ α p
        ((show ℝ→L[ℝ]EL from mfderiv IR IL (fun t : ℝ=>(actP).action (actualBookCircleExp t) p) 0) 1)=1) →
      ∃ β : Form EF Q0 2,Form.exteriorDerivative α=Form.pullback π β ∧
        ∃ (C : CFlow) (ε : ℝ), 0<ε ∧ ε<C.bump.rIn ∧
          ∀ (t : Clock(C)), |t.val|<ε →
            let a := level(t.val)
            letI := actualFreeOriginalQuotientChartedSpace hμ a hω rankAt(C,t) freeAt(C,t)
            letI := actual_free_original_quotient_isManifold hμ a hω rankAt(C,t) freeAt(C,t)
            letI : MeasurableSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := borel _
            letI : BorelSpace (ActualOriginalLiteralMomentOrbitSpace μ hμ a) := ⟨rfl⟩
            let Wt := actualFreeOriginalReducedSymplectic hμ a hω rankAt(C,t) freeAt(C,t)
            let ηt := actualFreeOriginalReducedLiouville hμ a hω rankAt(C,t) freeAt(C,t)
            ∃ hA : (W0.form-t.val • β).IsSymplectic,
              let A : SymplecticForm EF Q0 := ⟨W0.form-t.val • β,hA⟩
              actualOrientedTopIntegral Wt ηt (actualOriginalSmoothSymplecticVolume Wt) =
                actualOrientedTopIntegral W0 η0 (actualOriginalSmoothSymplecticVolume A) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c rOK
  letI := actual_original_regular_level_isManifold hμ c rOK
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω rOK hFree
  letI := actual_free_original_quotient_isManifold hμ c hω rOK hFree
  letI : MeasurableSpace Q0 := borel Q0
  letI : BorelSpace Q0 := ⟨rfl⟩
  dsimp only
  intro α hα hI hN
  obtain ⟨β,_hβs,_hβc,hB,_Chern,C,ε,hε,hr,hV⟩ :=
    exists_actual_original_rank_one_prescribed_connection_reduced_volume hμ c hω hFree hP α hα hI hN
  refine ⟨β,hB,C,ε,hε,hr,?_⟩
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

#print axioms literal_actual_prescribed_six_dimensional_fixed_level_volume
end Literal
end IndependentGate
