import CannasHarness.Chapter28ActualCornerPeriodDifference
import CannasHarness.Chapter28ActualGeneratingPotentialCommonCorner
import CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Metric Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualMarkedGeneratingPotentialTriangle
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualStockGaugeDescendedCocycle
open CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualOriginalCornerGaugeAngleLift
open CannasHarness.Chapter28ActualClosedConvexRadialPotential
open CannasHarness.Chapter28ActualGaugeCornerExteriorClosure
open CannasHarness.Chapter28ActualGeneratingPotentialAngleRead
open CannasHarness.Chapter28ActualGeneratingPotentialSubcorner
open CannasHarness.Chapter28ActualOriginalCornerGeneratingPotential
open CannasHarness.Chapter28ActualCornerPeriodDifference
open CannasHarness.Chapter28ActualGeneratingPotentialCommonCorner

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
local notation "Dɢ" => CircleProductModel N
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "Vᵃ" => (N→ℝ)
local notation "D" => CircleProductModel J
local notation "L" => (J→Circle)
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "P" => (L×C)
local notation "Uᵃ" => ((I⊕J)→ℝ)
local notation "X" => (L×(F×W))
local notation "Iₓ" => 𝓘(ℝ,D×(F×W))
local notation "T" => PartialDiffeomorph Iₓ Iₓ X X ∞
local notation "Y" => ActualMixedMomentCoordinates J
local notation "Dₛ" => actualGeneratingPotentialSubcorner
local notation "pot" => actualStockCornerGeneratingPotential
local notation "ep" => (actualStockCornerPairPeriodExp (I:=I) (J:=J))
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace (D×(F×W)) X := prodChartedSpace D L (F×W) (F×W)

/-- All equalities are equalities of real angles, actual radial
scalars, and true within derivatives, on one shared closed corner. -/
structure ActualStockCommonAnchorPotentialAdditivity
    (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (p:Y S) (K:Set (Y S)) (a b w:Y S→Uᵃ) : Prop where
  angles : EqOn w (fun u↦b u+a u) K
  potentials : EqOn (pot S R p w) (fun u↦pot S R p b u+pot S R p a u) K
  derivatives : EqOn (fderivWithin ℝ (pot S R p w) K)
    (fun u↦fderivWithin ℝ (pot S R p b) K u+fderivWithin ℝ (pot S R p a) K u) K
  first_slope : EqOn (fun u↦actualStockGaugePotentialSlope S R (fderivWithin ℝ (pot S R p a) K u)) a K
  middle_slope : EqOn (fun u↦actualStockGaugePotentialSlope S R (fderivWithin ℝ (pot S R p b) K u)) b K
  direct_slope : EqOn (fun u↦actualStockGaugePotentialSlope S R (fderivWithin ℝ (pot S R p w) K u)) w K

/-- The corner has a genuine relative open footprint in the
attained physical triple image, not an abstract intersection of
unrealized ambient values. -/
def ActualStockCommonAnchorPotentialTriangleData
    (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (c ν:V) (U:Set V) (r ε:ℝ) (a b w:Y S→Uᵃ) : Prop :=
  let p := actualStockMixedMomentEncode S R c ν
  let read := actualStockMixedMomentRead S R c
  let K := Dₛ S p r ε
  p∈K ∧ IsClosed K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ UniqueDiffOn ℝ K ∧
  MapsTo read K U ∧ (∃O:Set V,IsOpen O ∧ ν∈O ∧ O∩U⊆read '' K) ∧
  ActualStockCommonAnchorPotentialAdditivity S R p K a b w

/-- Restrict the three actual generating gauges of the *same*
triangle to one literal closed corner centered at the same attained
value. The product at that value cancels the constant phases, and
preconnectedness eliminates the integral-vector error. -/
theorem actualStockMomentGaugeTriangle_commonAnchorAdditivity
    (t₀₁ t₁₂ t₀₂:T) (m:X→V) (g:ActualOriginalStockMomentGaugeTriangle t₀₁ t₁₂ t₀₂ m m)
    (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (c ν:V)
    (r₀₁ ε₀₁ r₁₂ ε₁₂ r₀₂ ε₀₂:ℝ) (hR₀₁:0<r₀₁) (hE₀₁:0<ε₀₁)
    (hR₁₂:0<r₁₂) (hE₁₂:0<ε₁₂) (hR₀₂:0<r₀₂) (hE₀₂:0<ε₀₂)
    (a b w:Y S→Uᵃ)
    (h₀₁:ActualStockCornerGeneratingPotentialData S R c t₀₁ m g.first.down ν r₀₁ ε₀₁ a)
    (h₁₂:ActualStockCornerGeneratingPotentialData S R c t₁₂ m g.middle.down ν r₁₂ ε₁₂ b)
    (h₀₂:ActualStockCornerGeneratingPotentialData S R c t₀₂ m g.direct.down ν r₀₂ ε₀₂ w) :
    ∃r>0,∃ε>0,
      let p := actualStockMixedMomentEncode S R c ν
      let K := Dₛ S p r ε
      K⊆Dₛ S p r₀₁ ε₀₁ ∧ K⊆Dₛ S p r₁₂ ε₁₂ ∧ K⊆Dₛ S p r₀₂ ε₀₂ ∧
      ActualStockCommonAnchorPotentialTriangleData S R c ν
        (actualStockGaugePairMomentIntersection t₀₁ t₁₂ t₀₂ m m) r ε a b w := by
  let p := actualStockMixedMomentEncode S R c ν
  let Rₘ := actualStockMixedMomentRead S R c
  let U := actualStockGaugePairMomentIntersection t₀₁ t₁₂ t₀₂ m m
  let r := min r₀₁ (min r₁₂ r₀₂)
  let ε := min ε₀₁ (min ε₁₂ ε₀₂)
  let K := Dₛ S p r ε
  have hr : 0<r := lt_min hR₀₁ (lt_min hR₁₂ hR₀₂)
  have he : 0<ε := lt_min hE₀₁ (lt_min hE₁₂ hE₀₂)
  have hs₀₁ : K⊆Dₛ S p r₀₁ ε₀₁ :=
    actualGeneratingPotentialSubcorner_mono S p hr.le (min_le_left _ _) (min_le_left _ _)
  have hs₁₂ : K⊆Dₛ S p r₁₂ ε₁₂ := actualGeneratingPotentialSubcorner_mono S p hr.le
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_left _ _))
  have hs₀₂ : K⊆Dₛ S p r₀₂ ε₀₂ := actualGeneratingPotentialSubcorner_mono S p hr.le
    ((min_le_right _ _).trans (min_le_right _ _)) ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hp₀,_,_,_,_,hMap₀₁,hCover₀₁,ha₀,ha,_,_,_,hDer₀₁,hSlope₀₁,hRec₀₁⟩ := h₀₁
  obtain ⟨_,_,_,_,_,hMap₁₂,_,hb₀,hb,_,_,_,hDer₁₂,hSlope₁₂,hRec₁₂⟩ := h₁₂
  obtain ⟨_,_,_,_,_,hMap₀₂,_,hw₀,hw,_,_,_,hDer₀₂,hSlope₀₂,hRec₀₂⟩ := h₀₂
  obtain ⟨hCl,hCv,hInt,_,hp,hUn⟩ := actualGeneratingPotentialSubcorner_data S p r ε hr he hp₀
  have hMaps : MapsTo Rₘ K U := fun _ hu↦⟨hMap₀₁ (hs₀₁ hu),hMap₁₂ (hs₁₂ hu),hMap₀₂ (hs₀₂ hu)⟩
  have hCover := actualGeneratingPotentialSubcorner_relativeCover_resize S R c ν
    (actualStockGaugePairMomentImage t₀₁ m) U (fun _ h↦h.1) r₀₁ ε₀₁ r ε hr he hp₀ hCover₀₁
  have hν : ν∈U := (actualStockMixedMomentRead_encode S R c ν) ▸ hMaps hp
  let k₀₁ : U→P := g.first.down∘actualStockMomentOverlap01 t₀₁ t₁₂ t₀₂ m m
  let k₁₂ : U→P := g.middle.down∘actualStockMomentOverlap12 t₀₁ t₁₂ t₀₂ m m
  let k₀₂ : U→P := g.direct.down∘actualStockMomentOverlap02 t₀₁ t₁₂ t₀₂ m m
  have hComp (q:U) : k₀₂ q=k₁₂ q*k₀₁ q := g.cocycle.comp q
  let z : U := ⟨ν,hν⟩
  have hEq (u:Y S) (hu:u∈K) : ep (w u)=ep (b u)*ep (a u) := by
    let q:U := ⟨Rₘ u,hMaps hu⟩
    have hf := hRec₀₁ u (hs₀₁ hu) q.property.1 z.property.1
    have hm := hRec₁₂ u (hs₁₂ hu) q.property.2.1 z.property.2.1
    have hd := hRec₀₂ u (hs₀₂ hu) q.property.2.2 z.property.2.2
    rw [hSlope₀₁ u (hs₀₁ hu)] at hf
    rw [hSlope₁₂ u (hs₁₂ hu)] at hm
    rw [hSlope₀₂ u (hs₀₂ hu)] at hd
    change k₀₁ z*ep (a u)=k₀₁ q at hf
    change k₁₂ z*ep (b u)=k₁₂ q at hm
    change k₀₂ z*ep (w u)=k₀₂ q at hd
    apply mul_left_cancel (a:=k₀₂ z)
    calc
      k₀₂ z*ep (w u)=k₀₂ q := hd
      _ = k₁₂ q*k₀₁ q := hComp q
      _ = (k₁₂ z*ep (b u))*(k₀₁ z*ep (a u)) := by rw [hm,hf]
      _ = k₀₂ z*(ep (b u)*ep (a u)) := by rw [hComp z]; ac_rfl
  have hA := actualStockCornerPeriodOne_add_of_sameAnchor K hCv.isPreconnected p hp
    a b w (ha.mono hs₀₁).continuousOn (hb.mono hs₁₂).continuousOn (hw.mono hs₀₂).continuousOn
    ha₀ hb₀ hw₀ hEq
  have hP := actualStockCornerGeneratingPotential_add_on S R p K hCv hp a b w
    (ha.mono hs₀₁) (hb.mono hs₁₂) hA
  have hd₀₁ := actualStockCornerGeneratingPotential_withinDerivative_on_subcorner S R p a K _ hs₀₁ hUn hDer₀₁
  have hd₁₂ := actualStockCornerGeneratingPotential_withinDerivative_on_subcorner S R p b K _ hs₁₂ hUn hDer₁₂
  have hd₀₂ := actualStockCornerGeneratingPotential_withinDerivative_on_subcorner S R p w K _ hs₀₂ hUn hDer₀₂
  refine ⟨r,hr,ε,he,hs₀₁,hs₁₂,hs₀₂,hp,hCl,hCv,hInt,hUn,hMaps,hCover,hA,hP,?_,?_,?_,?_⟩
  · intro u hu
    change fderivWithin ℝ (pot S R p w) K u=
      fderivWithin ℝ (pot S R p b) K u+fderivWithin ℝ (pot S R p a) K u
    rw [hd₀₁ u hu,hd₁₂ u hu,hd₀₂ u hu]
    let L₁ := actualRadialOneFormCovector.comp (actualStockGaugeAngleFormOperator S R)
    change L₁ (w u)=L₁ (b u)+L₁ (a u)
    rw [show w u=b u+a u from hA hu,_root_.map_add]
  · intro u hu
    change actualStockGaugePotentialSlope S R (fderivWithin ℝ (pot S R p a) K u)=a u
    rw [hd₀₁ u hu]
    exact actualStockGaugePotentialSlope_ofForm S R (a u)
  · intro u hu
    change actualStockGaugePotentialSlope S R (fderivWithin ℝ (pot S R p b) K u)=b u
    rw [hd₁₂ u hu]
    exact actualStockGaugePotentialSlope_ofForm S R (b u)
  · intro u hu
    change actualStockGaugePotentialSlope S R (fderivWithin ℝ (pot S R p w) K u)=w u
    rw [hd₀₂ u hu]
    exact actualStockGaugePotentialSlope_ofForm S R (w u)

#print axioms actualStockMomentGaugeTriangle_commonAnchorAdditivity
end CannasHarness.Chapter28ActualMarkedGeneratingPotentialTriangle
