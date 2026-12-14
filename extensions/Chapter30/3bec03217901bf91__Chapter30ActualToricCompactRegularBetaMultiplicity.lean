import CannasHarness.Chapter30ActualToricRegularLevelComponents
import CannasHarness.Chapter30ActualToricRegularCanonicalBetaAtoms
import CannasHarness.Chapter30ActualToricRegularStabilizerFree
import Mathlib.MeasureTheory.Measure.Count

/-! For the same original compact regular level and its
already-constructed canonical beta measure, every orbit/component
has mass the reciprocal of the actual global kernel order.
The resulting measure is scalar counting even for several
components. No fiber-connectedness hypothesis is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal

namespace CannasHarness.Smooth.Ch30ToricMultiplicity
open Ch30ToricConnectedFiber Ch30ToricRegularFreeness Ch30ToricZeroBeta
open Ch30ActualPhaseCoarea Ch30ActualSliceLevelAtlas Ch30ActualRegularStabilizerFinite
open Ch30ActualCrossWindow Ch30ActualLiteralImageLevelOrbitQuotient Ch30ActualAffineSupport
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I M : Type} [Fintype I] {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [T2Space M] [PreconnectedSpace M]
local notation "DD" => CircleProductModel I
local notation "GG" => (I→Circle)
local notation "TD" => (DD→L[ℝ]ℝ)
local notation "ER" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ER)
local notation "ID" => 𝓘(ℝ,DD)
local notation "IT" => 𝓘(ℝ,TD)
local instance stockToricMultiplicityAtlas : ChartedSpace DD GG := standardCircleProductChartedSpace I

variable {ψ : SmoothAction (CircleProductModel I) (I→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M}
  (μ : M→(CircleProductModel I→L[ℝ]ℝ)) (hμ : IsMomentMap ψ w μ)
  (c : CircleProductModel I→L[ℝ]ℝ)
local notation "LL" => ActualNativeFixedLevel μ c
local notation "QQ" => ActualOriginalLiteralMomentOrbitSpace μ hμ c
local notation "q" => actualOriginalLiteralFixedLevelOrbitClass μ hμ c
local notation "K" => actualGlobalSmoothActionKernel ψ
local notation "cardK" => (Nat.card K:ℝ≥0∞)

include hμ in
/-- At an attained regular point the denominator is the actual
finite positive order, not `Nat.card` of an infinite group. -/
theorem actual_toric_original_global_kernel_finite_pos_at_regular_point
    (hn : Fintype.card I=n) (x : LL)
    (hx : Surjective (mfderiv IE IT μ x.val : ER→L[ℝ]TD)) :
    Finite K ∧ 0<Nat.card K := by
  letI : IsManifold ID ∞ GG := standardCircleProductIsManifold I
  have hf := actual_original_regular_stabilizer_is_finite μ hμ x.val hx
  rw [actual_toric_regular_original_stabilizer_eq_global_kernel μ hμ x.val hn hx] at hf
  letI : Finite K := hf
  exact ⟨hf,Nat.card_pos⟩

variable [SecondCountableTopology M]
/-- Genuine whole Borel measure on this literal quotient.
Compactness only enters the finite orbit census. For an empty
level the measure is zero; no positive kernel order is asserted. -/
theorem actual_toric_compact_regular_original_beta_eq_kernel_scaled_count
    (hω : ψ.IsSymplectic w) (hn : Fintype.card I=n)
    (hAll : ∀ z : LL,Surjective (mfderiv IE IT μ z.val : ER→L[ℝ]TD))
    (hC : IsCompact (μ ⁻¹' ({c}:Set TD))) :
    letI : MeasurableSpace QQ := borel QQ
    (actualCoareaOriginalRegularQuotientBeta hμ c hω hAll)=cardK⁻¹ • (Measure.count : Measure QQ) := by
  letI : MeasurableSpace QQ := borel QQ
  letI : BorelSpace QQ := ⟨rfl⟩
  letI : Finite QQ := actual_toric_compact_regular_original_level_finite_orbit_quotient μ hμ c hω hn hAll hC
  apply Measure.ext_of_singleton
  intro a
  obtain ⟨x,rfl⟩ := (actual_coarea_original_level_class_isOpenQuotientMap hμ c).surjective a
  have hA := actual_toric_regular_canonical_beta_atom hμ c hω hAll hn x
  have hA' := congrArg (fun v : Measure QQ=>v (univ:Set QQ)) hA
  change ((actualCoareaOriginalRegularQuotientBeta hμ c hω hAll)).restrict {q x} univ=((Nat.card (ψ.stabilizer x.val):ℝ≥0∞)⁻¹ • Measure.dirac (q x)) univ at hA'
  have hK := actual_toric_regular_original_stabilizer_eq_global_kernel μ hμ x.val hn (hAll x)
  rw [Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_univ _),mul_one,hK] at hA'
  have hM : MeasurableSet ({q x}:Set QQ) :=
    (actual_toric_regular_original_orbit_class_open μ hμ c hω hn x (hAll x)).measurableSet
  rw [Measure.smul_apply,Measure.count_singleton' hM,smul_eq_mul,mul_one]
  exact hA'

/-- The total mass is exactly the number of connected components
of the actual compact regular level divided by the actual
ineffective kernel order. Empty levels give zero under the
extended nonnegative convention; positive order on attained
levels is proved separately above. -/
theorem actual_toric_compact_regular_original_beta_mass_eq_components_over_kernel
    (hω : ψ.IsSymplectic w) (hn : Fintype.card I=n)
    (hAll : ∀ z : LL,Surjective (mfderiv IE IT μ z.val : ER→L[ℝ]TD))
    (hC : IsCompact (μ ⁻¹' ({c}:Set TD))) :
    (actualCoareaOriginalRegularQuotientBeta hμ c hω hAll) univ=(Nat.card (ConnectedComponents LL):ℝ≥0∞)/cardK := by
  classical
  letI : MeasurableSpace QQ := borel QQ
  letI : BorelSpace QQ := ⟨rfl⟩
  letI : DiscreteTopology QQ := actual_toric_regular_original_level_orbit_quotient_discrete μ hμ c hω hn hAll
  letI : Finite QQ := actual_toric_compact_regular_original_level_finite_orbit_quotient μ hμ c hω hn hAll hC
  letI : Fintype QQ := Fintype.ofFinite QQ
  have hN := Measure.count_apply_finset (α:=QQ) (Finset.univ : Finset QQ)
  rw [Finset.coe_univ,Finset.card_univ,←Nat.card_eq_fintype_card] at hN
  have hE := Nat.card_congr (actualToricRegularLevelComponentsEquivOriginalOrbits μ hμ c hω hn hAll)
  rw [actual_toric_compact_regular_original_beta_eq_kernel_scaled_count μ hμ c hω hn hAll hC,
    Measure.smul_apply,hN,smul_eq_mul,hE,div_eq_mul_inv,mul_comm]

/-- For the effective original action the normalizing factor
is 1, not the order of a separately chosen deck presentation. -/
theorem actual_toric_compact_effective_regular_original_beta_is_unweighted_count
    (hω : ψ.IsSymplectic w) (hn : Fintype.card I=n)
    (hAll : ∀ z : LL,Surjective (mfderiv IE IT μ z.val : ER→L[ℝ]TD))
    (hC : IsCompact (μ ⁻¹' ({c}:Set TD)))
    (hEff : ∀ g : GG,(∀ p : M,ψ.action g p=p)→g=1) :
    letI : MeasurableSpace QQ := borel QQ
    (actualCoareaOriginalRegularQuotientBeta hμ c hω hAll)=Measure.count ∧ (actualCoareaOriginalRegularQuotientBeta hμ c hω hAll) univ=(Nat.card (ConnectedComponents LL):ℝ≥0∞) := by
  letI : MeasurableSpace QQ := borel QQ
  have hK : K=⊥ := by
    apply le_antisymm _ bot_le
    intro g hg
    exact Subgroup.mem_bot.mpr (hEff g ((actual_mem_global_smooth_action_kernel ψ g).mp hg))
  have hN : Nat.card K=1 := by
    rw [hK]
    exact Nat.card_unique
  constructor
  · rw [actual_toric_compact_regular_original_beta_eq_kernel_scaled_count μ hμ c hω hn hAll hC,
      hN,Nat.cast_one,inv_one,one_smul]
  · rw [actual_toric_compact_regular_original_beta_mass_eq_components_over_kernel μ hμ c hω hn hAll hC,
      hN,Nat.cast_one,div_one]

#print axioms actual_toric_original_global_kernel_finite_pos_at_regular_point
#print axioms actual_toric_compact_regular_original_beta_eq_kernel_scaled_count
#print axioms actual_toric_compact_regular_original_beta_mass_eq_components_over_kernel
#print axioms actual_toric_compact_effective_regular_original_beta_is_unweighted_count
end CannasHarness.Smooth.Ch30ToricMultiplicity
