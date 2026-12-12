import CannasHarness.Chapter28ActualOriginalStockGaugeCornerSmooth

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 19000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace RawActualArbitraryCollapsedStockGaugeCorner
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualStockFreeMomentCalibration
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockPairGauge
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualStockGaugeDescendedCocycle
open CannasHarness.Chapter28ActualFiniteRadiusBoxes
open CannasHarness.Chapter28ActualFiniteEvenSquaredRadius
open CannasHarness.Chapter28ActualOriginalStockGaugeCornerSmooth

def genuineThreeEvenInteraction (x:ℝ×(Fin 3→ℝ)) : ℝ :=
  x.1*(x.2 0)^2*(x.2 1)^2 + (x.2 2)^2

/-- Two squared radii interact and a THIRD one varies in the SAME
box. The independently checked output is the literal even-to-square
function everywhere on the full corner, including the origin. -/
theorem threeLiteralSquaredSlots_jointSmooth_withExactValues (r:ℝ) (hr:0<r) :
    let Q := actualFinSquaredBox 3 (univ:Set ℝ) r
    let f := actualFinEvenSquareRead 3 genuineThreeEvenInteraction
    ContDiffOn ℝ ∞ f Q ∧ ∀x∈Q,f x=x.1*x.2 0*x.2 1+x.2 2 := by
  intro Q f
  let E := ℝ×(Fin 3→ℝ)
  have h0 : ContDiff ℝ ∞ (fun x:E↦(x.2 0)^2) :=
    ((contDiff_apply ℝ ℝ (0:Fin 3)).comp contDiff_snd).pow 2
  have h1 : ContDiff ℝ ∞ (fun x:E↦(x.2 1)^2) :=
    ((contDiff_apply ℝ ℝ (1:Fin 3)).comp contDiff_snd).pow 2
  have h2 : ContDiff ℝ ∞ (fun x:E↦(x.2 2)^2) :=
    ((contDiff_apply ℝ ℝ (2:Fin 3)).comp contDiff_snd).pow 2
  have hf : ContDiff ℝ ∞ genuineThreeEvenInteraction := ((contDiff_fst.mul h0).mul h1).add h2
  have hE (x:E) (_hx:x∈actualFinSignedBox 3 univ r) (i:Fin 3) :
      genuineThreeEvenInteraction (actualFinFlip 3 i x)=genuineThreeEvenInteraction x := by
    fin_cases i <;> simp [genuineThreeEvenInteraction,actualFinFlip,Function.update_of_ne,
      show (0:Fin 3)≠1 from by decide,show (0:Fin 3)≠2 from by decide,
      show (1:Fin 3)≠0 from by decide,show (1:Fin 3)≠2 from by decide,
      show (2:Fin 3)≠0 from by decide,show (2:Fin 3)≠1 from by decide]
  refine ⟨actualFinEvenSquareRead_smooth 3 univ r hr isClosed_univ convex_univ (by simp)
    genuineThreeEvenInteraction hf.contDiffOn hE,?_⟩
  intro x hx
  have hn (i:Fin 3) : 0≤x.2 i := ((actualIntervalProduct_mem _ _ _).mp hx.2 i).1
  change x.1*(Real.sqrt (x.2 0))^2*(Real.sqrt (x.2 1))^2+(Real.sqrt (x.2 2))^2=_
  rw [Real.sq_sqrt (hn 0),Real.sq_sqrt (hn 1),Real.sq_sqrt (hn 2)]

local notation "I" => Fin 4
local notation "J" => Fin 1
local notation "N" => Fin 5
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "P" => (L×C)
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold Iɢ ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)
local notation "S₀" => ({0,1,2}:Finset I)

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual old gauge and its actual physical descent are kept.
Three simultaneous collapsed slots and ONE nonzero complex slot
give a genuine mixed vertex of the normalized coordinate box,
rather than an all-zero proxy. -/
theorem actualOldGauge_threeCollapsed_oneUncollapsed_cornerSmooth
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V) (hμ:IsMomentMap ψ η μ)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (δ:PartialDiffeomorph Iₓ Iₓ X X ∞) (hD:δ.source⊆A.nativeChart.source)
    (hStable:∀a:P,∀x∈δ.source,actualStockOverlapPairAction a x∈δ.source)
    (g:actualStockGaugeOpen δ→P) (hg:ActualStockPairGauge δ g)
    (k:actualStockGaugePairMomentImage δ (μ∘A.nativeChart)→P)
    (hk:ActualStockMomentGaugeDescends δ (μ∘A.nativeChart) g k)
    (x:X) (hx:x∈δ.source) (h₀:x.2.2 0=0) (h₁:x.2.2 1=0) (h₂:x.2.2 2=0) (h₃:x.2.2 3≠0) :
    let c := μ (A.nativeChart (1,0))
    let s := actualStockFreeMomentCalibration R c A.coframe A.tail A.tail_smooth
    ActualStockMomentGaugeCornerSmooth S₀ R c s δ (μ∘A.nativeChart) k (μ (A.nativeChart x)) := by
  have hMask (i:I) : i∈S₀↔x.2.2 i=0 := by
    have hMem₀ : (0:I)∈S₀ := by decide
    have hMem₁ : (1:I)∈S₀ := by decide
    have hMem₂ : (2:I)∈S₀ := by decide
    have hMem₃ : (3:I)∉S₀ := by decide
    fin_cases i
    · exact iff_of_true hMem₀ h₀
    · exact iff_of_true hMem₁ h₁
    · exact iff_of_true hMem₂ h₂
    · exact iff_of_false hMem₃ h₃
  exact actualOriginalStockMomentGaugeCornerSmooth ψ η μ hμ B R H χ hMark A δ hD hStable g hg k hk S₀ x hx hMask

#print axioms threeLiteralSquaredSlots_jointSmooth_withExactValues
#print axioms actualOldGauge_threeCollapsed_oneUncollapsed_cornerSmooth
end RawActualArbitraryCollapsedStockGaugeCorner
