import CannasHarness.Chapter28ActualStockTripleMomentImage

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockGaugeDescendedCocycle
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockPairGauge
open CannasHarness.Chapter28ActualStockFullGaugeTriple
open CannasHarness.Chapter28ActualStockTripleMomentImage

variable {I J:Type} [Fintype I] [Fintype J]
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "P" => (L×C)
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "T" => PartialDiffeomorph Iₓ Iₓ X X ∞
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)
variable {V:Type} [TopologicalSpace V]

/-- The literal physical covector at an actual overlap point. -/
def actualStockGaugeMomentProjection (t:T) (m:X→V) (x:actualStockGaugeOpen t) :
    actualStockGaugePairMomentImage t m :=
  ⟨m x.1,mem_image_of_mem m x.property⟩

/-- Descending is a genuine continuous range-lift of the native
gauge, not arbitrary values prescribed on the boundary. -/
def ActualStockMomentGaugeDescends (t:T) (m:X→V)
    (g:actualStockGaugeOpen t→P) (k:actualStockGaugePairMomentImage t m→P) : Prop :=
  Continuous k ∧ ∀x:actualStockGaugeOpen t,k (actualStockGaugeMomentProjection t m x)=g x

def actualStockMomentOverlap01 (t₀₁ t₁₂ t₀₂:T) (m₀ m₁:X→V)
    (q:actualStockGaugePairMomentIntersection t₀₁ t₁₂ t₀₂ m₀ m₁) : actualStockGaugePairMomentImage t₀₁ m₀ :=
  ⟨q.1,q.property.1⟩

def actualStockMomentOverlap12 (t₀₁ t₁₂ t₀₂:T) (m₀ m₁:X→V)
    (q:actualStockGaugePairMomentIntersection t₀₁ t₁₂ t₀₂ m₀ m₁) : actualStockGaugePairMomentImage t₁₂ m₁ :=
  ⟨q.1,q.property.2.1⟩

def actualStockMomentOverlap02 (t₀₁ t₁₂ t₀₂:T) (m₀ m₁:X→V)
    (q:actualStockGaugePairMomentIntersection t₀₁ t₁₂ t₀₂ m₀ m₁) : actualStockGaugePairMomentImage t₀₂ m₀ :=
  ⟨q.1,q.property.2.2⟩

theorem actualStockMomentOverlap01_continuous (t₀₁ t₁₂ t₀₂:T) (m₀ m₁:X→V) :
    Continuous (actualStockMomentOverlap01 t₀₁ t₁₂ t₀₂ m₀ m₁) :=
  continuous_subtype_val.subtype_mk _

theorem actualStockMomentOverlap12_continuous (t₀₁ t₁₂ t₀₂:T) (m₀ m₁:X→V) :
    Continuous (actualStockMomentOverlap12 t₀₁ t₁₂ t₀₂ m₀ m₁) :=
  continuous_subtype_val.subtype_mk _

theorem actualStockMomentOverlap02_continuous (t₀₁ t₁₂ t₀₂:T) (m₀ m₁:X→V) :
    Continuous (actualStockMomentOverlap02 t₀₁ t₁₂ t₀₂ m₀ m₁) :=
  continuous_subtype_val.subtype_mk _

/-- The whole torus cocycle on the common actual physical moment
range. This retains the equality with the true attained triple
image and the exact physical moment readout of the first
comparison. -/
structure ActualStockMomentGaugeCocycle
    (t₀₁ t₁₂ t₀₂:T) (m₀ m₁:X→V)
    (k₀₁:actualStockGaugePairMomentImage t₀₁ m₀→P)
    (k₁₂:actualStockGaugePairMomentImage t₁₂ m₁→P)
    (k₀₂:actualStockGaugePairMomentImage t₀₂ m₀→P) : Prop where
  domain : actualStockGaugeTripleMomentImage t₀₁ t₁₂ t₀₂ m₀=
    actualStockGaugePairMomentIntersection t₀₁ t₁₂ t₀₂ m₀ m₁
  sameMoment : ∀x∈t₀₁.source,m₁ (t₀₁ x)=m₀ x
  firstContinuous : Continuous k₀₁
  middleContinuous : Continuous k₁₂
  directContinuous : Continuous k₀₂
  comp : ∀q:actualStockGaugePairMomentIntersection t₀₁ t₁₂ t₀₂ m₀ m₁,
    k₀₂ (actualStockMomentOverlap02 t₀₁ t₁₂ t₀₂ m₀ m₁ q)=
      k₁₂ (actualStockMomentOverlap12 t₀₁ t₁₂ t₀₂ m₀ m₁ q)*
      k₀₁ (actualStockMomentOverlap01 t₀₁ t₁₂ t₀₂ m₀ m₁ q)

variable [DecidableEq I]

/-- Descend the **full** multiplicative law. Any point of the common
physical-range intersection has an actual witness on the genuine
triple source by the named domain identity. Its intermediate
stock point has the exact same original physical covector. -/
theorem actualStockPairGauge_fullCocycle_onMomentOverlap
    (t₀₁ t₁₂ t₀₂:T) (m₀ m₁:X→V)
    (hDom:actualStockGaugeTripleMomentImage t₀₁ t₁₂ t₀₂ m₀=
      actualStockGaugePairMomentIntersection t₀₁ t₁₂ t₀₂ m₀ m₁)
    (hM:∀x∈t₀₁.source,m₁ (t₀₁ x)=m₀ x)
    (hComp:EqOn t₀₂ (t₁₂∘t₀₁) (actualStockGaugeTripleOpen t₀₁ t₁₂ t₀₂:Set X))
    (g₀₁:actualStockGaugeOpen t₀₁→P) (g₁₂:actualStockGaugeOpen t₁₂→P) (g₀₂:actualStockGaugeOpen t₀₂→P)
    (hg₀₁:ActualStockPairGauge t₀₁ g₀₁)
    (hg₁₂:ActualStockPairGauge t₁₂ g₁₂)
    (hg₀₂:ActualStockPairGauge t₀₂ g₀₂)
    (k₀₁:actualStockGaugePairMomentImage t₀₁ m₀→P)
    (k₁₂:actualStockGaugePairMomentImage t₁₂ m₁→P)
    (k₀₂:actualStockGaugePairMomentImage t₀₂ m₀→P)
    (hk₀₁:ActualStockMomentGaugeDescends t₀₁ m₀ g₀₁ k₀₁)
    (hk₁₂:ActualStockMomentGaugeDescends t₁₂ m₁ g₁₂ k₁₂)
    (hk₀₂:ActualStockMomentGaugeDescends t₀₂ m₀ g₀₂ k₀₂) :
    ActualStockMomentGaugeCocycle t₀₁ t₁₂ t₀₂ m₀ m₁ k₀₁ k₁₂ k₀₂ := by
  refine ⟨hDom,hM,hk₀₁.1,hk₁₂.1,hk₀₂.1,?_⟩
  intro q
  have hq : q.1∈actualStockGaugeTripleMomentImage t₀₁ t₁₂ t₀₂ m₀ := hDom.symm ▸ q.property
  obtain ⟨x,hx,hm⟩ := hq
  let z : actualStockGaugeTripleOpen t₀₁ t₁₂ t₀₂ := ⟨x,hx⟩
  let x₀₁ := actualStockGaugeTriple01 t₀₁ t₁₂ t₀₂ z
  let x₁₂ := actualStockGaugeTriple12 t₀₁ t₁₂ t₀₂ z
  let x₀₂ := actualStockGaugeTriple02 t₀₁ t₁₂ t₀₂ z
  have h01 : actualStockMomentOverlap01 t₀₁ t₁₂ t₀₂ m₀ m₁ q=
      actualStockGaugeMomentProjection t₀₁ m₀ x₀₁ := Subtype.ext hm.symm
  have h12 : actualStockMomentOverlap12 t₀₁ t₁₂ t₀₂ m₀ m₁ q=
      actualStockGaugeMomentProjection t₁₂ m₁ x₁₂ := Subtype.ext ((hM x hx.1.1).trans hm).symm
  have h02 : actualStockMomentOverlap02 t₀₁ t₁₂ t₀₂ m₀ m₁ q=
      actualStockGaugeMomentProjection t₀₂ m₀ x₀₂ := Subtype.ext hm.symm
  rw [h01,h12,h02,hk₀₁.2 x₀₁,hk₁₂.2 x₁₂,hk₀₂.2 x₀₂]
  exact actualStockPairGauge_fullCocycle t₀₁ t₁₂ t₀₂ hComp g₀₁ g₁₂ g₀₂ hg₀₁ hg₁₂ hg₀₂ z

variable {N:Type} [Fintype N]
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N

omit [DecidableEq I] in
/-- After the SAME actual integral marking, all three functions on
the common physical moment range are continuous original-torus
maps and their whole-group cocycle holds. -/
theorem ActualStockMomentGaugeCocycle.marked
    {t₀₁ t₁₂ t₀₂:T} {m₀ m₁:X→V}
    {k₀₁:actualStockGaugePairMomentImage t₀₁ m₀→P}
    {k₁₂:actualStockGaugePairMomentImage t₁₂ m₁→P}
    {k₀₂:actualStockGaugePairMomentImage t₀₂ m₀→P}
    (hC:ActualStockMomentGaugeCocycle t₀₁ t₁₂ t₀₂ m₀ m₁ k₀₁ k₁₂ k₀₂)
    (B:Basis (I⊕J) ℤ (N→ℤ)) :
    let U := actualStockGaugePairMomentIntersection t₀₁ t₁₂ t₀₂ m₀ m₁
    let b := actualStockOverlapPairMark B
    let f₀₁ : U→G := b∘k₀₁∘actualStockMomentOverlap01 t₀₁ t₁₂ t₀₂ m₀ m₁
    let f₁₂ : U→G := b∘k₁₂∘actualStockMomentOverlap12 t₀₁ t₁₂ t₀₂ m₀ m₁
    let f₀₂ : U→G := b∘k₀₂∘actualStockMomentOverlap02 t₀₁ t₁₂ t₀₂ m₀ m₁
    Continuous f₀₁ ∧ Continuous f₁₂ ∧ Continuous f₀₂ ∧ ∀q:U,f₀₂ q=f₁₂ q*f₀₁ q := by
  intro U b f₀₁ f₁₂ f₀₂
  have hb := (actualStockOverlapPairMark_smooth B).continuous
  refine ⟨hb.comp (hC.firstContinuous.comp (actualStockMomentOverlap01_continuous t₀₁ t₁₂ t₀₂ m₀ m₁)),
    hb.comp (hC.middleContinuous.comp (actualStockMomentOverlap12_continuous t₀₁ t₁₂ t₀₂ m₀ m₁)),
    hb.comp (hC.directContinuous.comp (actualStockMomentOverlap02_continuous t₀₁ t₁₂ t₀₂ m₀ m₁)),?_⟩
  intro q
  exact (congrArg (b:P→G) (hC.comp q)).trans (map_mul b _ _)

#print axioms actualStockMomentOverlap12_continuous
#print axioms actualStockPairGauge_fullCocycle_onMomentOverlap
#print axioms ActualStockMomentGaugeCocycle.marked
end CannasHarness.Chapter28ActualStockGaugeDescendedCocycle
