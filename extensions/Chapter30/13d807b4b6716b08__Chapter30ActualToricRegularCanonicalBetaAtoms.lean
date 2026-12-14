import CannasHarness.Chapter30ActualToricZeroDimensionalLevelPacket

/-! On the literal original regular-level quotient, the unique
already-glued canonical measure has a Dirac atom at each orbit.
The exact original stabilizer is retained. A whole-level unit
mass conclusion has explicit free and single-orbit hypotheses. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ToricZeroBeta
open Ch30ActualPhaseCoarea Ch30ActualPhaseHaar Ch30ActualSliceLevelAtlas
open Ch30ActualCrossWindow Ch30ActualBetaBorelGluing Ch30ActualLiteralImageLevelOrbitQuotient
open Ch30ActualRegularStabilizerFinite
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I M : Type} [Fintype I] {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M] [SecondCountableTopology M]
local notation "D" => CircleProductModel I
local notation "G" => (I→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "ID" => 𝓘(ℝ,D)
local notation "IT" => 𝓘(ℝ,TD)
local instance stockAtlasForToricRegularAtoms : ChartedSpace D G := standardCircleProductChartedSpace I
variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  {μ : M→(CircleProductModel I→L[ℝ]ℝ)} (hμ : IsMomentMap ψ w μ)
  (c : CircleProductModel I→L[ℝ]ℝ) (hω : ψ.IsSymplectic w)
local notation "L" => ActualNativeFixedLevel μ c
local notation "Q" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "q" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
attribute [local instance] ActualOriginalCoarseBetaWindow.normedModel
  ActualOriginalCoarseBetaWindow.realModel ActualOriginalCoarseBetaWindow.finiteModel
  ActualOriginalCoarseBetaWindow.topSlice ActualOriginalCoarseBetaWindow.chartSlice
  ActualOriginalCoarseBetaWindow.smoothSlice ActualOriginalCoarseBetaWindow.hausdorffSlice
  ActualOriginalCoarseBetaWindow.finiteH ActualOriginalCoarseBetaWindow.actionH

/-- The canonical measure already glued on the original
quotient is identified on the true singleton open using the
actual chart packet centered at this original level point. -/
theorem actual_toric_regular_canonical_beta_atom
    (hAll : ∀ z : L,Surjective (mfderiv IS IT μ z.val : ES→L[ℝ]TD))
    (hn : Fintype.card I=n) (z : L) :
    letI : MeasurableSpace Q := borel Q
    (actualCoareaOriginalRegularQuotientBeta hμ c hω hAll).restrict ({q z}:Set Q) =
      (Nat.card (ψ.stabilizer z.val):ℝ≥0∞)⁻¹ • Measure.dirac (q z) := by
  letI : MeasurableSpace Q := borel Q
  letI : IsManifold ID ∞ G := standardCircleProductIsManifold I
  let ν := actualCoareaOriginalRegularQuotientBeta hμ c hω hAll
  have hν := actual_coarea_original_reg_quotient_beta_condition hμ c hω hAll
  obtain ⟨P,hH,_,hMem⟩ :=
    exists_actual_original_regular_beta_window_packet hω μ hμ (actualStockPhaseMulSmooth (I:=I)) c z (hAll z)
  have hImg := actual_toric_parent_beta_packet_image_singleton P hn
  have hEq : P.window.originalOrbitAnchor μ hμ c P.center=q z := by
    have hm : q z∈({P.window.originalOrbitAnchor μ hμ c P.center}:Set Q) := hImg ▸ hMem
    exact (mem_singleton_iff.mp hm).symm
  have hImg' : (P.openImage:Set Q)={q z} := hImg.trans (congrArg (fun u : Q=>({u}:Set Q)) hEq)
  change ν.restrict ({q z}:Set Q)=_
  rw [←hImg',hν P,actual_toric_parent_beta_packet_dirac P hn hω,hH,hEq]

/-- The original single-orbit hypothesis is on genuine level
points, and freeness on the original stabilizer. Neither is
obtained just by observing that the quotient is zero-dimensional. -/
theorem actual_toric_one_free_regular_orbit_has_unit_canonical_beta
    (hAll : ∀ z : L,Surjective (mfderiv IS IT μ z.val : ES→L[ℝ]TD))
    (hn : Fintype.card I=n) (z : L)
    (hFree : ψ.stabilizer z.val=⊥)
    (hOrbit : ∀ y : L,∃ g : G,ψ.action g z.val=y.val) :
    letI : MeasurableSpace Q := borel Q
    actualCoareaOriginalRegularQuotientBeta hμ c hω hAll=Measure.dirac (q z) ∧
      actualCoareaOriginalRegularQuotientBeta hμ c hω hAll univ=1 := by
  letI : MeasurableSpace Q := borel Q
  have hU : ({q z}:Set Q)=univ := by
    apply Set.eq_univ_of_forall
    intro s
    obtain ⟨y,rfl⟩ := (actual_coarea_original_level_class_isOpenQuotientMap hμ c).surjective s
    have he := (actual_original_literal_fixed_level_orbit_class_eq_iff μ hμ c z y).mpr (hOrbit y)
    exact mem_singleton_iff.mpr he.symm
  have hA := actual_toric_regular_canonical_beta_atom hμ c hω hAll hn z
  have hCard : Nat.card (ψ.stabilizer z.val)=1 := by
    rw [hFree]
    exact Nat.card_unique
  rw [hU,Measure.restrict_univ,hCard,Nat.cast_one,inv_one,one_smul] at hA
  refine ⟨hA,?_⟩
  rw [hA]
  exact Measure.dirac_apply_of_mem (mem_univ _)

#print axioms actual_toric_regular_canonical_beta_atom
#print axioms actual_toric_one_free_regular_orbit_has_unit_canonical_beta
end CannasHarness.Smooth.Ch30ToricZeroBeta
