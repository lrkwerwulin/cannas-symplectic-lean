import CannasHarness.Chapter28ActualStockPairGauge
import CannasHarness.Chapter28ActualNativeMarkedTripleTransition

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockFullGaugeTriple
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeMarkedTripleTransition
open CannasHarness.Chapter28ActualStockAxisPhaseDensity
open CannasHarness.Chapter28ActualStockPairGauge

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

/-- The actual open set where all three named transition maps are
defined in the required composition order. The middle source is
pulled back by the actual first chart comparison. -/
def actualStockGaugeTripleOpen (t₀₁ t₁₂ t₀₂:T) : TopologicalSpace.Opens X :=
  ⟨actualSuccessiveNativeOverlap t₀₁ t₁₂ ∩ t₀₂.source,
    (actualSuccessiveNativeOverlap_open t₀₁ t₁₂).inter t₀₂.open_source⟩

def actualStockGaugeTriple01 (t₀₁ t₁₂ t₀₂:T) (x:actualStockGaugeTripleOpen t₀₁ t₁₂ t₀₂) :
    actualStockGaugeOpen t₀₁ :=
  ⟨x.1,x.property.1.1⟩

def actualStockGaugeTriple12 (t₀₁ t₁₂ t₀₂:T) (x:actualStockGaugeTripleOpen t₀₁ t₁₂ t₀₂) :
    actualStockGaugeOpen t₁₂ :=
  ⟨t₀₁ x.1,x.property.1.2⟩

def actualStockGaugeTriple02 (t₀₁ t₁₂ t₀₂:T) (x:actualStockGaugeTripleOpen t₀₁ t₁₂ t₀₂) :
    actualStockGaugeOpen t₀₂ :=
  ⟨x.1,x.property.2⟩

theorem actualStockGaugeTriple01_continuous (t₀₁ t₁₂ t₀₂:T) :
    Continuous (actualStockGaugeTriple01 t₀₁ t₁₂ t₀₂) :=
  continuous_subtype_val.subtype_mk _

theorem actualStockGaugeTriple12_continuous (t₀₁ t₁₂ t₀₂:T) :
    Continuous (actualStockGaugeTriple12 t₀₁ t₁₂ t₀₂) := by
  let U := actualStockGaugeTripleOpen t₀₁ t₁₂ t₀₂
  have hS : (U:Set X)⊆t₀₁.source := fun _ hx↦hx.1.1
  have hC : Continuous (fun x:U↦t₀₁ x.1) := (t₀₁.contMDiffOn_toFun.continuousOn.mono hS).restrict
  exact hC.subtype_mk _

theorem actualStockGaugeTriple02_continuous (t₀₁ t₁₂ t₀₂:T) :
    Continuous (actualStockGaugeTriple02 t₀₁ t₁₂ t₀₂) :=
  continuous_subtype_val.subtype_mk _

variable [DecidableEq I]

/-- Density inside the actual triple open subtype is obtained by
varying a genuine complex coordinate in the full stock chart. -/
theorem actualStockGaugeTripleNonzero_dense (t₀₁ t₁₂ t₀₂:T) (i:I) :
    Dense {x:actualStockGaugeTripleOpen t₀₁ t₁₂ t₀₂ | x.1.2.2 i≠0} := by
  let U := actualStockGaugeTripleOpen t₀₁ t₁₂ t₀₂
  let S := {x:U | x.1.2.2 i≠0}
  have hE : (Subtype.val:U→X) '' S = (U:Set X) ∩ {x:X | x.2.2 i≠0} := by
    ext x
    constructor
    · rintro ⟨⟨y,hy⟩,hNz,rfl⟩
      exact ⟨hy,hNz⟩
    · rintro ⟨hx,hn⟩
      exact ⟨⟨x,hx⟩,hn,rfl⟩
  intro x
  apply closure_subtype.mpr
  rw [hE]
  exact actualStockAxisNonzero_denseWithin i U.isOpen x.property

/-- Composition of the actual chart maps forces the multiplicative
identity in the FULL stock pair torus. The angular factor is fixed
by the true ratio everywhere. The actual Circle factors at zero
are determined by joint continuity from nonzero coordinates in
this same genuine triple overlap. -/
theorem actualStockPairGauge_fullCocycle
    (t₀₁ t₁₂ t₀₂:T)
    (hComp:EqOn t₀₂ (t₁₂∘t₀₁) (actualStockGaugeTripleOpen t₀₁ t₁₂ t₀₂:Set X))
    (g₀₁:actualStockGaugeOpen t₀₁→P) (g₁₂:actualStockGaugeOpen t₁₂→P) (g₀₂:actualStockGaugeOpen t₀₂→P)
    (hg₀₁:ActualStockPairGauge t₀₁ g₀₁)
    (hg₁₂:ActualStockPairGauge t₁₂ g₁₂)
    (hg₀₂:ActualStockPairGauge t₀₂ g₀₂) :
    ∀x:actualStockGaugeTripleOpen t₀₁ t₁₂ t₀₂,
      g₀₂ (actualStockGaugeTriple02 t₀₁ t₁₂ t₀₂ x)=
        g₁₂ (actualStockGaugeTriple12 t₀₁ t₁₂ t₀₂ x)*g₀₁ (actualStockGaugeTriple01 t₀₁ t₁₂ t₀₂ x) := by
  let U := actualStockGaugeTripleOpen t₀₁ t₁₂ t₀₂
  let p := actualStockGaugeTriple01 t₀₁ t₁₂ t₀₂
  let q := actualStockGaugeTriple12 t₀₁ t₁₂ t₀₂
  let r := actualStockGaugeTriple02 t₀₁ t₁₂ t₀₂
  have h1 : Continuous (g₀₁∘p) := hg₀₁.smooth.continuous.comp (actualStockGaugeTriple01_continuous t₀₁ t₁₂ t₀₂)
  have h2 : Continuous (g₁₂∘q) := hg₁₂.smooth.continuous.comp (actualStockGaugeTriple12_continuous t₀₁ t₁₂ t₀₂)
  have h3 : Continuous (g₀₂∘r) := hg₀₂.smooth.continuous.comp (actualStockGaugeTriple02_continuous t₀₁ t₁₂ t₀₂)
  have ha (i:I) :
      (fun x:U↦((g₀₂ (r x)).2 i:Complex))=
      (fun x:U↦((g₁₂ (q x)).2 i:Complex)*((g₀₁ (p x)).2 i:Complex)) := by
    let e : P→Complex := fun b↦(b.2 i:Complex)
    have he : Continuous e := continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
    apply Continuous.ext_on (actualStockGaugeTripleNonzero_dense t₀₁ t₁₂ t₀₂ i) (he.comp h3)
      ((he.comp h2).mul (he.comp h1))
    intro x hx
    apply mul_right_cancel₀ (show x.1.2.2 i≠0 from hx)
    calc
      ((g₀₂ (r x)).2 i:Complex)*x.1.2.2 i=(t₀₂ x.1).2.2 i := hg₀₂.slice (r x) i
      _=(t₁₂ (t₀₁ x.1)).2.2 i := congrArg (fun z:X↦z.2.2 i) (hComp x.property)
      _=((g₁₂ (q x)).2 i:Complex)*(t₀₁ x.1).2.2 i := (hg₁₂.slice (q x) i).symm
      _=(((g₁₂ (q x)).2 i:Complex)*((g₀₁ (p x)).2 i:Complex))*x.1.2.2 i := by
        rw [mul_assoc,show ((g₀₁ (p x)).2 i:Complex)*x.1.2.2 i=(t₀₁ x.1).2.2 i from hg₀₁.slice (p x) i]
  intro x
  refine Prod.ext ?_ (funext ?_)
  · change (g₀₂ (r x)).1=(g₁₂ (q x)).1*(g₀₁ (p x)).1
    apply mul_right_cancel (b:=x.1.1)
    calc
      (g₀₂ (r x)).1*x.1.1=(t₀₂ x.1).1 := hg₀₂.angle (r x)
      _=(t₁₂ (t₀₁ x.1)).1 := congrArg (@Prod.fst L (F×W)) (hComp x.property)
      _=(g₁₂ (q x)).1*(t₀₁ x.1).1 := (hg₁₂.angle (q x)).symm
      _=((g₁₂ (q x)).1*(g₀₁ (p x)).1)*x.1.1 := by
        rw [mul_assoc,show (g₀₁ (p x)).1*x.1.1=(t₀₁ x.1).1 from hg₀₁.angle (p x)]
  · intro i
    apply Circle.ext
    change ((g₀₂ (r x)).2 i:Complex)=((g₁₂ (q x)).2 i:Complex)*((g₀₁ (p x)).2 i:Complex)
    exact congrFun (ha i) x

#print axioms actualStockGaugeTriple12_continuous
#print axioms actualStockGaugeTripleNonzero_dense
#print axioms actualStockPairGauge_fullCocycle
end CannasHarness.Chapter28ActualStockFullGaugeTriple
