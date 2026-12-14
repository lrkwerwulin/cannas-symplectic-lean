import CannasHarness.Chapter30ActualToricRegularCanonicalBetaAtoms

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ToricZeroBeta.Raw
open Ch30ActualPhaseCoarea Ch30ActualSliceLevelAtlas
open Ch30ActualCrossWindow CannasHarness.Chapter29StandardCircleProductManifold

local notation "DD" => CircleProductModel (Fin 2)
local notation "GG" => (Fin 2→Circle)
local notation "TD" => (DD→L[ℝ]ℝ)
local notation "E4" => RealCoordinates 4
local instance rawToricAtlas : ChartedSpace DD GG := standardCircleProductChartedSpace (Fin 2)
variable {M : Type} [TopologicalSpace M] [ChartedSpace (RealCoordinates 4) M]
  [IsManifold 𝓘(ℝ,RealCoordinates 4) ∞ M] [T2Space M] [SecondCountableTopology M]

/-- The actual finite stabilizer is counted, not merely its
effective action on the zero-dimensional local level. -/
theorem raw_toric_original_measure_of_actual_orbit
    (ψ : SmoothAction DD GG E4 M) (w : SymplecticForm E4 M) (f : M→TD)
    (hm : IsMomentMap ψ w f) (v : TD) (hs : ψ.IsSymplectic w)
    (hAll : ∀ z : ActualNativeFixedLevel f v,
      Surjective (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,TD) f z.val : E4→L[ℝ]TD))
    (z : ActualNativeFixedLevel f v) :
    let Q := ActualOriginalLiteralMomentOrbitSpace (G:=GG) (D:=DD) (M:=M) (n:=2) (ψ:=ψ) (η:=w) f hm v
    letI : MeasurableSpace Q := borel Q
    let q : Q := actualOriginalLiteralFixedLevelOrbitClass (G:=GG) (D:=DD) (E:=E4) (M:=M) (ψ:=ψ) (w:=w) f hm v z
    let m : @Measure Q (borel Q) := actualCoareaOriginalRegularQuotientBeta (I:=Fin 2) (n:=2) (ψ:=ψ) (w:=w) (μ:=f) hm v hs hAll
    m.restrict ({q}:Set Q) = (Nat.card {g : GG // ψ.action g z.val=z.val}:ℝ≥0∞)⁻¹ • Measure.dirac q :=
  actual_toric_regular_canonical_beta_atom (I:=Fin 2) (n:=2) (ψ:=ψ) (w:=w) (μ:=f) hm v hs hAll rfl z

theorem raw_toric_same_original_free_single_level_volume
    (ψ : SmoothAction DD GG E4 M) (w : SymplecticForm E4 M) (f : M→TD)
    (hm : IsMomentMap ψ w f) (v : TD) (hs : ψ.IsSymplectic w)
    (hAll : ∀ z : ActualNativeFixedLevel f v,
      Surjective (mfderiv 𝓘(ℝ,E4) 𝓘(ℝ,TD) f z.val : E4→L[ℝ]TD))
    (z : ActualNativeFixedLevel f v)
    (hf : ∀ g : GG,ψ.action g z.val=z.val→g=1)
    (ho : ∀ x : ActualNativeFixedLevel f v,∃ a : GG,ψ.action a z.val=x.val) :
    let Q := ActualOriginalLiteralMomentOrbitSpace (G:=GG) (D:=DD) (M:=M) (n:=2) (ψ:=ψ) (η:=w) f hm v
    letI : MeasurableSpace Q := borel Q
    let m : @Measure Q (borel Q) := actualCoareaOriginalRegularQuotientBeta (I:=Fin 2) (n:=2) (ψ:=ψ) (w:=w) (μ:=f) hm v hs hAll
    m univ=1 := by
  have hF : ψ.stabilizer z.val=⊥ := by
    apply le_antisymm _ bot_le
    intro g hg
    exact Subgroup.mem_bot.mpr (hf g hg)
  exact (actual_toric_one_free_regular_orbit_has_unit_canonical_beta (I:=Fin 2) (n:=2)
    (ψ:=ψ) (w:=w) (μ:=f) hm v hs hAll rfl z hF ho).2

#print axioms raw_toric_original_measure_of_actual_orbit
#print axioms raw_toric_same_original_free_single_level_volume
end CannasHarness.Smooth.Ch30ToricZeroBeta.Raw
