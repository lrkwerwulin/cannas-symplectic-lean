import CannasHarness.Chapter28ActualDistinctAnchorAngleDefect
import CannasHarness.Chapter28ActualClosedCornerAffineGeneratingDefect
import CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Metric Module
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualOriginalTriangleAffineRemainder
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualStockGaugeDescendedCocycle
open CannasHarness.Chapter28ActualOriginalStockMomentGaugeTriangle
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualOriginalCornerGaugeAngleLift
open CannasHarness.Chapter28ActualMarkedGaugeAnglePairing
open CannasHarness.Chapter28ActualGeneratingPotentialSubcorner
open CannasHarness.Chapter28ActualOriginalCornerGeneratingPotential
open CannasHarness.Chapter28ActualCornerPeriodDifference
open CannasHarness.Chapter28ActualDistinctAnchorAngleDefect
open CannasHarness.Chapter28ActualClosedCornerAffineGeneratingDefect

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
local notation "V" => (CircleProductModel N→L[ℝ]ℝ)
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
local notation "Cov" => actualStockGaugeAngleOneFormOperator
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace (D×(F×W)) X := prodChartedSpace D L (F×W) (F×W)

/-- The overlap means the literal intersection of all three
verified corners, with their potentially different physical centers. -/
def actualStockDistinctAnchorCommonCorner
    (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (c ν₀₁ ν₁₂ ν₀₂:V) (r₀₁ ε₀₁ r₁₂ ε₁₂ r₀₂ ε₀₂:ℝ) : Set (Y S) :=
  Dₛ S (actualStockMixedMomentEncode S R c ν₀₁) r₀₁ ε₀₁∩
  (Dₛ S (actualStockMixedMomentEncode S R c ν₁₂) r₁₂ ε₁₂∩
    Dₛ S (actualStockMixedMomentEncode S R c ν₀₂) r₀₂ ε₀₂)

/-- The affine term can be read as the original physical
moment difference paired with the calibrated native period tangent.
The affine coordinate origin drops out exactly. -/
theorem actualStockGaugeAngleOneFormOperator_physicalDifference
    (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (c v q:V) (κ:Uᵃ) :
    Cov S R κ (actualStockMixedMomentEncode S R c v-actualStockMixedMomentEncode S R c q)=
      (v-q) (actualStockMarkedAngleTangent R κ) := by
  have hD : actualStockMixedMomentEncode S R c v-actualStockMixedMomentEncode S R c q=
      actualStockMixedMomentEncodeLinear S R (v-q) := by
    rw [actualStockMixedMomentEncode_affine S R c v,actualStockMixedMomentEncode_affine S R c q,
      _root_.map_sub]
    abel
  rw [hD,actualStockGaugeAngleOneFormOperator_apply,actualStockMixedMomentReadLinear_leftInverse]

/-- Retain the true native three-arrow domain and all three original
anchor phases. Scalar identities use the exact within derivative in
the common corner and the original signed physical covector. -/
def ActualStockDistinctAnchorAffineRemainderData
    (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (c ν₀₁ ν₁₂ ν₀₂:V)
    (t₀₁ t₁₂ t₀₂:T) (m:X→V) (g:ActualOriginalStockMomentGaugeTriangle t₀₁ t₁₂ t₀₂ m m)
    (r₀₁ ε₀₁ r₁₂ ε₁₂ r₀₂ ε₀₂:ℝ) (a b w:Y S→Uᵃ) (q:Y S) : Prop :=
  let Eₘ := actualStockMixedMomentEncode S R c
  let Rₘ := actualStockMixedMomentRead S R c
  let p₀₁ := Eₘ ν₀₁
  let p₁₂ := Eₘ ν₁₂
  let p₀₂ := Eₘ ν₀₂
  let K := actualStockDistinctAnchorCommonCorner S R c ν₀₁ ν₁₂ ν₀₂ r₀₁ ε₀₁ r₁₂ ε₁₂ r₀₂ ε₀₂
  let U := actualStockGaugeTripleMomentImage t₀₁ t₁₂ t₀₂ m
  let κ := w q-(b q+a q)
  let G := fun u↦pot S R p₀₂ w u-(pot S R p₁₂ b u+pot S R p₀₁ a u)
  let Γ := Cov S R κ
  IsClosed K ∧ Convex ℝ K ∧ UniqueDiffOn ℝ K ∧ Rₘ '' K=U∩Eₘ ⁻¹' K ∧
    ∃(hν₀₁:ν₀₁∈actualStockGaugePairMomentImage t₀₁ m)
      (hν₁₂:ν₁₂∈actualStockGaugePairMomentImage t₁₂ m)
      (hν₀₂:ν₀₂∈actualStockGaugePairMomentImage t₀₂ m),
      let C₀₁ := g.first.down ⟨ν₀₁,hν₀₁⟩
      let C₁₂ := g.middle.down ⟨ν₁₂,hν₁₂⟩
      let C₀₂ := g.direct.down ⟨ν₀₂,hν₀₂⟩
      ep κ=(C₁₂*C₀₁)/C₀₂ ∧
      ((∀i:I⊕J,κ i∈range (Int.cast:ℤ→ℝ)) ↔ C₀₂=C₁₂*C₀₁) ∧
      EqOn (fun u↦w u-(b u+a u)) (fun _↦κ) K ∧
      (∀u∈K,HasFDerivWithinAt G Γ K u) ∧
      EqOn (fderivWithin ℝ G K) (fun _↦Γ) K ∧
      EqOn G (fun u↦G q+Γ (u-q)) K ∧
      EqOn G (fun u↦G q+(Rₘ u-Rₘ q) (actualStockMarkedAngleTangent R κ)) K ∧
      EqOn (actualStockRecenteredGeneratingPotential S R p₀₂ q K w)
        (fun u↦actualStockRecenteredGeneratingPotential S R p₁₂ q K b u+
          actualStockRecenteredGeneratingPotential S R p₀₁ q K a u) K

/-- Distinct actual anchors may have disjoint corners; when their
literal common corner is full-dimensional, the original comparison
cocycle forces the exact (not generally integral) affine defect there. -/
theorem actualStockMomentGaugeTriangle_distinctAnchorAffineRemainder
    (t₀₁ t₁₂ t₀₂:T) (m:X→V) (g:ActualOriginalStockMomentGaugeTriangle t₀₁ t₁₂ t₀₂ m m)
    (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (c ν₀₁ ν₁₂ ν₀₂:V)
    (r₀₁ ε₀₁ r₁₂ ε₁₂ r₀₂ ε₀₂:ℝ) (a b w:Y S→Uᵃ)
    (h₀₁:ActualStockCornerGeneratingPotentialData S R c t₀₁ m g.first.down ν₀₁ r₀₁ ε₀₁ a)
    (h₁₂:ActualStockCornerGeneratingPotentialData S R c t₁₂ m g.middle.down ν₁₂ r₁₂ ε₁₂ b)
    (h₀₂:ActualStockCornerGeneratingPotentialData S R c t₀₂ m g.direct.down ν₀₂ r₀₂ ε₀₂ w) :
    let K := actualStockDistinctAnchorCommonCorner S R c ν₀₁ ν₁₂ ν₀₂ r₀₁ ε₀₁ r₁₂ ε₁₂ r₀₂ ε₀₂
    (interior K).Nonempty→∀q∈K,
      ActualStockDistinctAnchorAffineRemainderData S R c ν₀₁ ν₁₂ ν₀₂ t₀₁ t₁₂ t₀₂ m g
        r₀₁ ε₀₁ r₁₂ ε₁₂ r₀₂ ε₀₂ a b w q := by
  intro K hInt q hq
  let Eₘ := actualStockMixedMomentEncode S R c
  let Rₘ := actualStockMixedMomentRead S R c
  let p₀₁ := Eₘ ν₀₁
  let p₁₂ := Eₘ ν₁₂
  let p₀₂ := Eₘ ν₀₂
  let U := actualStockGaugePairMomentIntersection t₀₁ t₁₂ t₀₂ m m
  let κ := w q-(b q+a q)
  let G := fun u↦pot S R p₀₂ w u-(pot S R p₁₂ b u+pot S R p₀₁ a u)
  let Γ := Cov S R κ
  obtain ⟨_,hp₀₁,hCl₀₁,hCv₀₁,_,hMap₀₁,_,_,ha,_,_,_,hDer₀₁,hSlope₀₁,hRec₀₁⟩ := h₀₁
  obtain ⟨_,hp₁₂,hCl₁₂,hCv₁₂,_,hMap₁₂,_,_,hb,_,_,_,hDer₁₂,hSlope₁₂,hRec₁₂⟩ := h₁₂
  obtain ⟨_,hp₀₂,hCl₀₂,hCv₀₂,_,hMap₀₂,_,_,hw,_,_,_,hDer₀₂,hSlope₀₂,hRec₀₂⟩ := h₀₂
  have hCl : IsClosed K := hCl₀₁.inter (hCl₁₂.inter hCl₀₂)
  have hCv : Convex ℝ K := hCv₀₁.inter (hCv₁₂.inter hCv₀₂)
  have hUn : UniqueDiffOn ℝ K := uniqueDiffOn_convex hCv hInt
  have hs₀₁ : K⊆Dₛ S p₀₁ r₀₁ ε₀₁ := fun _ hu↦hu.1
  have hs₁₂ : K⊆Dₛ S p₁₂ r₁₂ ε₁₂ := fun _ hu↦hu.2.1
  have hs₀₂ : K⊆Dₛ S p₀₂ r₀₂ ε₀₂ := fun _ hu↦hu.2.2
  have hMap : MapsTo Rₘ K U := fun _ hu↦⟨hMap₀₁ (hs₀₁ hu),hMap₁₂ (hs₁₂ hu),hMap₀₂ (hs₀₂ hu)⟩
  have hFoot : Rₘ '' K=actualStockGaugeTripleMomentImage t₀₁ t₁₂ t₀₂ m∩Eₘ ⁻¹' K := by
    rw [g.cocycle.domain]
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      refine ⟨hMap hu,?_⟩
      change actualStockMixedMomentEncode S R c (actualStockMixedMomentRead S R c u)∈K
      rwa [actualStockMixedMomentEncode_read]
    · rintro ⟨_,hv⟩
      exact ⟨Eₘ v,hv,actualStockMixedMomentRead_encode S R c v⟩
  have hν₀₁ : ν₀₁∈actualStockGaugePairMomentImage t₀₁ m :=
    (actualStockMixedMomentRead_encode S R c ν₀₁) ▸ hMap₀₁ hp₀₁
  have hν₁₂ : ν₁₂∈actualStockGaugePairMomentImage t₁₂ m :=
    (actualStockMixedMomentRead_encode S R c ν₁₂) ▸ hMap₁₂ hp₁₂
  have hν₀₂ : ν₀₂∈actualStockGaugePairMomentImage t₀₂ m :=
    (actualStockMixedMomentRead_encode S R c ν₀₂) ▸ hMap₀₂ hp₀₂
  let C₀₁ := g.first.down ⟨ν₀₁,hν₀₁⟩
  let C₁₂ := g.middle.down ⟨ν₁₂,hν₁₂⟩
  let C₀₂ := g.direct.down ⟨ν₀₂,hν₀₂⟩
  let k₀₁ : U→P := g.first.down∘actualStockMomentOverlap01 t₀₁ t₁₂ t₀₂ m m
  let k₁₂ : U→P := g.middle.down∘actualStockMomentOverlap12 t₀₁ t₁₂ t₀₂ m m
  let k₀₂ : U→P := g.direct.down∘actualStockMomentOverlap02 t₀₁ t₁₂ t₀₂ m m
  have hG (z:U) : k₀₂ z=k₁₂ z*k₀₁ z := g.cocycle.comp z
  have hComp (u:Y S) (hu:u∈K) : C₀₂*ep (w u)=(C₁₂*C₀₁)*ep (b u+a u) := by
    let z : U := ⟨Rₘ u,hMap hu⟩
    have hf := hRec₀₁ u (hs₀₁ hu) z.property.1 hν₀₁
    have hm := hRec₁₂ u (hs₁₂ hu) z.property.2.1 hν₁₂
    have hd := hRec₀₂ u (hs₀₂ hu) z.property.2.2 hν₀₂
    rw [hSlope₀₁ u (hs₀₁ hu)] at hf
    rw [hSlope₁₂ u (hs₁₂ hu)] at hm
    rw [hSlope₀₂ u (hs₀₂ hu)] at hd
    change C₀₁*ep (a u)=k₀₁ z at hf
    change C₁₂*ep (b u)=k₁₂ z at hm
    change C₀₂*ep (w u)=k₀₂ z at hd
    calc
      C₀₂*ep (w u)=k₀₂ z := hd
      _=k₁₂ z*k₀₁ z := hG z
      _=(C₁₂*ep (b u))*(C₀₁*ep (a u)) := by rw [hf,hm]
      _=(C₁₂*C₀₁)*ep (b u+a u) := by rw [actualStockCornerPairPeriodExp_add]; ac_rfl
  obtain ⟨hRatio,hAngle⟩ := actualStockDistinctAnchorAngleDefect_constant K hCv.isPreconnected q hq
    a b w (ha.mono hs₀₁).continuousOn (hb.mono hs₁₂).continuousOn (hw.mono hs₀₂).continuousOn C₀₁ C₁₂ C₀₂ hComp
  have hInteger := actualStockAnchorPhaseRatio_integral_iff κ C₀₁ C₁₂ C₀₂ hRatio
  obtain ⟨hDer,hDer',hAffine,hBased⟩ := actualStockCornerGeneratingPotential_affineDefect S R
    p₀₁ p₁₂ p₀₂ q K hCv hUn hq a b w κ hAngle
    (fun u hu↦(hDer₀₁ u (hs₀₁ hu)).mono hs₀₁)
    (fun u hu↦(hDer₁₂ u (hs₁₂ hu)).mono hs₁₂)
    (fun u hu↦(hDer₀₂ u (hs₀₂ hu)).mono hs₀₂)
  refine ⟨hCl,hCv,hUn,hFoot,hν₀₁,hν₁₂,hν₀₂,hRatio,hInteger,hAngle,hDer,hDer',hAffine,?_,hBased⟩
  intro u hu
  have he := actualStockGaugeAngleOneFormOperator_physicalDifference S R c (Rₘ u) (Rₘ q) κ
  simp only [Rₘ,actualStockMixedMomentEncode_read] at he
  exact (hAffine hu).trans (congrArg (fun s:ℝ↦G q+s) he)

#print axioms actualStockGaugeAngleOneFormOperator_physicalDifference
#print axioms actualStockMomentGaugeTriangle_distinctAnchorAffineRemainder
end CannasHarness.Chapter28ActualOriginalTriangleAffineRemainder
