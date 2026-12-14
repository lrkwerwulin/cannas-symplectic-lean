import CannasHarness.Chapter29NativeHorizontalBilinearFactor
import CannasHarness.Chapter29ActualFacetOriginalProjectionPhaseJets

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetOriginalReducedBilinear
open CannasHarness.Chapter29NativeHorizontalBilinearFactor
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSplit
open CannasHarness.Chapter29ActualFacetOriginalZeroCharacteristic
open CannasHarness.Chapter29ActualFacetOriginalProjectionPhaseJets

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "H" => (facetPhaseNormal A).ker
local notation "Z" => facetLevel A
local notation "Q" => facetQuotient A
local notation "Ez" => facetZeroModel A
local notation "Ered" => (K → ℂ)
local notation "Iz" => 𝓘(ℝ,Ez)
local notation "Iq" => 𝓘(ℝ,Ered)
local notation "π" => facetActualOrbitProject A
local notation "ZA" => facetZeroNativeChartedSpace A hP (facetVertex_realIndependent_of_integerReadouts A hInt)
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "β" => facetZeroNativeBookRestrictedBilinear A hP hInt
local notation "S" => facetActualOrbitProjectionSplitLinear A hP hInt
local notation "Rot(" g ")" => facetLevelRotation A (g : H).val

/-- At each actual level point use the true centered section differential
as a lift. This already uses that point's original chart and projection. -/
def facetActualReducedBilinearCandidate (x : Z) : Ered →L[ℝ] Ered →L[ℝ] ℝ :=
  letI := ZA
  letI := QA
  (β x).bilinearComp (S x) (S x)

local notation "C" => facetActualReducedBilinearCandidate A hP hInt

set_option maxHeartbeats 2500000 in
theorem facetActualReducedBilinearCandidate_pullback (x : Z) :
    letI := ZA
    letI := QA
    (C x).bilinearComp (mfderiv Iz Iq π x) (mfderiv Iz Iq π x) = β x := by
  letI := ZA
  letI := QA
  let p : Ez →L[ℝ] Ered := mfderiv Iz Iq π x
  let s : Ered →L[ℝ] Ez := S x
  let βx : Ez →L[ℝ] Ez →L[ℝ] ℝ := β x
  have hAlt : ∀ u, βx u u = 0 := facetZeroNativeBookRestrictedBilinear_alternating A hP hInt x
  have hs : p.comp s = ContinuousLinearMap.id ℝ Ered :=
    facetActualOrbitProjectionSplitLinear_comp A hP hInt x
  have hV (u : Ez) (hu : p u = 0) : βx u = 0 := by
    have h : u ∈ (mfderiv Iz Iq π x).ker := hu
    rwa [← facetZeroNativeBookRadical_eq_quotientVertical A hP hInt x] at h
  change (βx.bilinearComp s s).bilinearComp p p = βx
  exact realContinuousBilinear_factor_pullback βx hAlt p s hs hV

theorem facetActualReducedBilinearCandidate_alternating (x : Z) (u : Ered) :
    C x u u = 0 := by
  letI := ZA
  letI := QA
  exact facetZeroNativeBookRestrictedBilinear_alternating A hP hInt x (S x u)

/-- The candidate does not change when a single true original phase
moves the level point in its fibre. Use its genuine fixed-phase jet and
literal projection chain rule, not a family of locally chosen angles. -/
theorem facetActualReducedBilinearCandidate_phase (g : H) (x : Z) : C (Rot(g) x) = C x := by
  letI := ZA
  letI := QA
  let y := Rot(g) x
  let p : Ez →L[ℝ] Ered := mfderiv Iz Iq π x
  let q : Ez →L[ℝ] Ered := mfderiv Iz Iq π y
  let d : Ez →L[ℝ] Ez := mfderiv Iz Iz (Rot(g)) x
  have hd (u : Ez) : q (d u) = p u :=
    DFunLike.congr_fun (facetActualOrbitProject_mfderiv_phase A hP hInt g x) u
  have hC₁ (u v : Ez) : C x (p u) (p v) = β x u v :=
    DFunLike.congr_fun (DFunLike.congr_fun (facetActualReducedBilinearCandidate_pullback A hP hInt x) u) v
  have hC₂ (u v : Ez) : C y (q u) (q v) = β y u v :=
    DFunLike.congr_fun (DFunLike.congr_fun (facetActualReducedBilinearCandidate_pullback A hP hInt y) u) v
  have hRot (u v : Ez) : β y (d u) (d v) = β x u v :=
    DFunLike.congr_fun (DFunLike.congr_fun (facetZeroNativeBookRestrictedBilinear_phase A hP hInt g x) u) v
  refine realContinuousBilinear_pullback_injective p (facetActualOrbitProject_mfderiv_surjective A hP hInt x) ?_
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change C y (p u) (p v) = C x (p u) (p v)
  calc
    _ = C y (q (d u)) (q (d v)) := (congrArg₂ (fun a b : Ered ↦ C y a b) (hd u) (hd v)).symm
    _ = β y (d u) (d v) := hC₂ (d u) (d v)
    _ = β x u v := hRot u v
    _ = _ := (hC₁ u v).symm

theorem facetActualReducedBilinearCandidate_same_fibre {x y : Z} (h : π x = π y) :
    C x = C y := by
  obtain ⟨g,hg⟩ := facetActualOrbitProject_same_fibre_phase A h
  exact ((facetActualReducedBilinearCandidate_phase A hP hInt g x).symm).trans (congrArg C hg)

/-- Actual quotient recursion on the same original orbit equivalence.
The independence proof is internal, so no quotient representative
or globally chosen smooth section enters the resulting tensor family. -/
def facetActualReducedBilinear : Q → Ered →L[ℝ] Ered →L[ℝ] ℝ :=
  Quotient.lift C (fun _ _ hr ↦ facetActualReducedBilinearCandidate_same_fibre A hP hInt
    (Quotient.sound hr))

local notation "B" => facetActualReducedBilinear A hP hInt

theorem facetActualReducedBilinear_at_representative (x : Z) : B (π x) = C x := rfl

theorem facetActualReducedBilinear_pullback (x : Z) :
    letI := ZA
    letI := QA
    (B (π x)).bilinearComp (mfderiv Iz Iq π x) (mfderiv Iz Iq π x) = β x :=
  facetActualReducedBilinearCandidate_pullback A hP hInt x

theorem facetActualReducedBilinear_alternating (q : Q) (u : Ered) : B q u u = 0 := by
  refine Quotient.inductionOn q ?_
  intro x
  exact facetActualReducedBilinearCandidate_alternating A hP hInt x u

/-- Exact section independence, including any other smooth local section
jet once it satisfies the true native right-inverse equation. -/
theorem facetActualReducedBilinear_by_any_split (x : Z) (s : Ered →L[ℝ] Ez) :
    letI := ZA
    letI := QA
    (mfderiv Iz Iq π x).comp s = ContinuousLinearMap.id ℝ Ered →
    B (π x) = (β x).bilinearComp s s := by
  letI := ZA
  letI := QA
  intro hs
  let p : Ez →L[ℝ] Ered := mfderiv Iz Iq π x
  have hA (u v : Ez) : B (π x) (p u) (p v) = β x u v :=
    DFunLike.congr_fun (DFunLike.congr_fun (facetActualReducedBilinear_pullback A hP hInt x) u) v
  have hS (u : Ered) : p (s u) = u := DFunLike.congr_fun hs u
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change B (π x) u v = β x (s u) (s v)
  exact (congrArg₂ (fun a b : Ered ↦ B (π x) a b) (hS u) (hS v)).symm.trans (hA (s u) (s v))

#print axioms facetActualReducedBilinearCandidate_pullback
#print axioms facetActualReducedBilinearCandidate_alternating
#print axioms facetActualReducedBilinearCandidate_phase
#print axioms facetActualReducedBilinearCandidate_same_fibre
#print axioms facetActualReducedBilinear
#print axioms facetActualReducedBilinear_at_representative
#print axioms facetActualReducedBilinear_pullback
#print axioms facetActualReducedBilinear_alternating
#print axioms facetActualReducedBilinear_by_any_split
end CannasHarness.Chapter29ActualFacetOriginalReducedBilinear
