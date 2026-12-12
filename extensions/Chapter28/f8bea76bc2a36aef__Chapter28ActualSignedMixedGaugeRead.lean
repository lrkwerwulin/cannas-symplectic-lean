import CannasHarness.Chapter28ActualOriginalMixedCornerGeometry

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualSignedMixedGaugeRead
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPairGauge
open CannasHarness.Chapter28ActualMixedStockMeridian

variable {I J:Type} [Fintype I] [Fintype J]
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "P" => (L×C)
local notation "A" => ((J→Complex)×(I→Complex))
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Dᶜ" => CircleProductModel I
local notation "Iᶜ" => 𝓘(ℝ,Dᶜ)
local notation "Iᴾ" => (Iᴸ.prod Iᶜ)
local notation "Y" => ActualMixedMomentCoordinates J
local notation "T" => PartialDiffeomorph Iₓ Iₓ X X ∞
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance activeAtlas : ChartedSpace Dᶜ C := standardCircleProductChartedSpace I
local instance pairAtlas : ChartedSpace (D×Dᶜ) P := prodChartedSpace D L Dᶜ C
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)

omit [Fintype I] [Fintype J] in
/-- The simultaneous ordinary complex reads of the genuine native
angle and active Circle factors. -/
def actualStockPairGaugeComplexRead (p:P) : A :=
  ((fun j↦(p.1 j:Complex)),fun i↦(p.2 i:Complex))

theorem actualStockPairGaugeComplexRead_smooth :
    ContMDiff Iᴾ 𝓘(ℝ,A) ∞ (actualStockPairGaugeComplexRead (I:=I) (J:=J)) :=
  ((standardCircleProduct_complex_coe_contMDiff J).comp contMDiff_fst).prodMk_space
    ((standardCircleProduct_complex_coe_contMDiff I).comp contMDiff_snd)

variable [DecidableEq I]

/-- Actual space-side domain: positive uncollapsed parameters
AND membership of the real signed meridian in the same chart
overlap. No independent larger box is assumed. -/
def actualStockSignedGaugeWindow (S:Finset I) (s:Diffeomorph Iₓ Iₓ X X ∞) (δ:T) : Set (Y S) :=
  actualStockMixedPositiveParameters S ∩ (actualStockMixedMeridian S s) ⁻¹' δ.source

theorem actualStockSignedGaugeWindow_open (S:Finset I) (s:Diffeomorph Iₓ Iₓ X X ∞) (δ:T) :
    IsOpen (actualStockSignedGaugeWindow S s δ) :=
  (actualStockMixedPositiveParameters_open S).inter
    (δ.open_source.preimage (actualStockMixedMeridian_continuous S s))

/-- Native gauge on the actual signed meridian. The arbitrary
zero outside the valid native source is never used in a claimed
identity or regularity statement. -/
def actualStockSignedMixedGaugeRead (S:Finset I) (s:Diffeomorph Iₓ Iₓ X X ∞)
    (δ:T) (g:actualStockGaugeOpen δ→P) (x:Y S) : A := by
  classical
  exact if hx:actualStockMixedMeridian S s x∈δ.source then
    actualStockPairGaugeComplexRead (g ⟨actualStockMixedMeridian S s x,hx⟩) else 0

theorem actualStockSignedMixedGaugeRead_eq (S:Finset I) (s:Diffeomorph Iₓ Iₓ X X ∞)
    (δ:T) (g:actualStockGaugeOpen δ→P) (x:Y S) (hx:actualStockMixedMeridian S s x∈δ.source) :
    actualStockSignedMixedGaugeRead S s δ g x=
      actualStockPairGaugeComplexRead (g ⟨actualStockMixedMeridian S s x,hx⟩) := by
  unfold actualStockSignedMixedGaugeRead
  rw [dif_pos hx]

/-- Smoothness of the true native gauge read on the actual mixed
signed domain, by composition with the same original atlas and
the inherited open subtype, before any square-root descent. -/
theorem actualStockSignedMixedGaugeRead_smoothOn (S:Finset I) (s:Diffeomorph Iₓ Iₓ X X ∞)
    (δ:T) (g:actualStockGaugeOpen δ→P) (hg:ActualStockPairGauge δ g) :
    ContDiffOn ℝ ∞ (actualStockSignedMixedGaugeRead S s δ g) (actualStockSignedGaugeWindow S s δ) := by
  let K := actualStockMixedMeridian S s
  let U : TopologicalSpace.Opens (Y S) := ⟨actualStockSignedGaugeWindow S s δ,actualStockSignedGaugeWindow_open S s δ⟩
  let Uδ := actualStockGaugeOpen δ
  let p : U→Uδ := fun x↦⟨K x.1,x.property.2⟩
  have hV : ContMDiff 𝓘(ℝ,Y S) 𝓘(ℝ,Y S) ∞ (Subtype.val:U→Y S) := contMDiff_subtype_val
  have hK : ContMDiff 𝓘(ℝ,Y S) Iₓ ∞ ((Subtype.val:Uδ→X)∘p) :=
    (actualStockMixedMeridian_smoothOn S s).comp_contMDiff hV (fun x↦x.property.1)
  have hp : ContMDiff 𝓘(ℝ,Y S) Iₓ ∞ p :=
    (ContMDiff.subtypeVal_comp_iff Uδ p).mp hK
  have hF : ContMDiff 𝓘(ℝ,Y S) 𝓘(ℝ,A) ∞ (fun x:U↦actualStockSignedMixedGaugeRead S s δ g x.1) :=
    ((actualStockPairGaugeComplexRead_smooth.comp hg.smooth).comp hp).congr
      (fun x↦actualStockSignedMixedGaugeRead_eq S s δ g x.1 x.property.2)
  intro x hx
  let xx : U := ⟨x,hx⟩
  have hx' : ContMDiffAt 𝓘(ℝ,Y S) 𝓘(ℝ,A) ∞ (actualStockSignedMixedGaugeRead S s δ g) x :=
    (contMDiffAt_subtype_iff (U:=U) (x:=xx)).mp (hF xx)
  exact (contMDiffAt_iff_contDiffAt.mp hx').contDiffWithinAt

#print axioms actualStockPairGaugeComplexRead_smooth
#print axioms actualStockSignedGaugeWindow_open
#print axioms actualStockSignedMixedGaugeRead_smoothOn
end CannasHarness.Chapter28ActualSignedMixedGaugeRead
