import CannasHarness.Chapter29ActualFacetAuthorQuotientProjection
import CannasHarness.Chapter29ActualFacetOriginalResidualTorusSmooth

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section

open Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetAuthorResidualTorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetAuthorLevelDilation
open CannasHarness.Chapter29ActualFacetAuthorOrbitDilation
open CannasHarness.Chapter29ActualFacetAuthorQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetAuthorQuotientProjection
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalResidualTorusDescends
open CannasHarness.Chapter29ActualFacetOriginalResidualTorusSmooth

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "G" => (↥A.indices → Circle)
local notation "T" => (K → Circle)
local notation "W" => facetAuthorLevel A
local notation "QW" => facetAuthorQuotient A
local notation "QZ" => facetQuotient A
local notation "πw" => facetAuthorOrbitProjection A
local notation "πz" => facetActualOrbitProject A
local notation "FQ" => facetAuthorQuotientHomeomorph A
local notation "L" => facetAuthorLevelHomeomorph A
local notation "b" => facetPhaseNormal A
local notation "RZ" => facetActualResidualRotation A hP hInt
local notation "AQ" => facetAuthorQuotientNativeChartedSpace A hP hInt
local notation "ZQ" => facetQuotientOriginalChartedSpace A hP hInt
local notation "TA" => standardCircleProductChartedSpace K
local notation "It" => 𝓘(ℝ,CircleProductModel K)
local notation "Iq" => 𝓘(ℝ,K → ℂ)
local notation "DF" => facetAuthorQuotientDiffeomorph A hP hInt

/-- The residual rotations on the actual literal w-orbit quotient.
The representative identity below identifies this with the unchanged
author coordinate phase action through the actual normal monomials. -/
def facetAuthorResidualRotation (t : T) (q : QW) : QW :=
  (FQ).symm (RZ t (FQ q))

local notation "RW" => facetAuthorResidualRotation A hP hInt

theorem facetAuthorResidualRotation_dilation (t : T) (q : QW) :
    FQ (RW t q) = RZ t (FQ q) := (FQ).apply_symm_apply _

theorem facetAuthorResidualRotation_comp (t : T) :
    (FQ : QW → QZ) ∘ RW t = RZ t ∘ FQ :=
  funext (facetAuthorResidualRotation_dilation A hP hInt t)

/-- This uses the actual kernel and the literal w projection; every
coordinate phase lift has this exact effect on every representative. -/
theorem facetAuthorResidualRotation_project (g : G) (w : W) :
    RW (b g) (πw w) = πw (facetAuthorLevelRotation A g w) := by
  apply (FQ).injective
  have hp : FQ (πw w) = πz (L w) := facetAuthorQuotientHomeomorph_mk A w
  calc
    FQ (RW (b g) (πw w)) = RZ (b g) (πz (L w)) :=
      (facetAuthorResidualRotation_dilation A hP hInt (b g) (πw w)).trans (congrArg (RZ (b g)) hp)
    _ = πz (facetLevelRotation A g (L w)) := facetActualResidualRotation_project A hP hInt g (L w)
    _ = FQ (πw (facetAuthorLevelRotation A g w)) :=
      (facetAuthorQuotientHomeomorph_mk_rotation A g w).symm

theorem facetAuthorResidualRotation_of_lift (t : T) (g : G) (hg : b g = t) (w : W) :
    RW t (πw w) = πw (facetAuthorLevelRotation A g w) := by
  rw [← hg,facetAuthorResidualRotation_project]

theorem facetAuthorResidualRotation_one (q : QW) : RW 1 q = q := by
  apply (FQ).injective
  rw [facetAuthorResidualRotation_dilation,facetActualResidualRotation_one]

theorem facetAuthorResidualRotation_mul (t s : T) (q : QW) :
    RW (t * s) q = RW t (RW s q) := by
  apply (FQ).injective
  simp only [facetAuthorResidualRotation_dilation,facetActualResidualRotation_mul]

/-- The projection and the original monomial phase formula characterize
the action; no arbitrary lift choices in w-coordinates are required. -/
theorem facetAuthorResidualRotation_unique (C : T → QW → QW)
    (hC : ∀ (g : G) (w : W), C (b g) (πw w) = πw (facetAuthorLevelRotation A g w)) :
    C = RW := by
  let C' : T → QZ → QZ := fun t q ↦ FQ (C t ((FQ).symm q))
  have hC' (g : G) (z : facetLevel A) :
      C' (b g) (πz z) = πz (facetLevelRotation A g z) := by
    change FQ (C (b g) ((FQ).symm (πz z))) = _
    have hp : (FQ).symm (πz z) = πw ((L).symm z) := facetAuthorQuotientHomeomorph_symm_mk A z
    have hr : FQ (πw (facetAuthorLevelRotation A g ((L).symm z))) =
        πz (facetLevelRotation A g (L ((L).symm z))) :=
      facetAuthorQuotientHomeomorph_mk_rotation A g ((L).symm z)
    rw [hp,hC,hr,(L).apply_symm_apply]
  have he := facetActualResidualRotation_unique A hP hInt C' hC'
  funext t q
  apply (FQ).injective
  have hq := congrFun (congrFun he t) (FQ q)
  change FQ (C t ((FQ).symm (FQ q))) = _ at hq
  rw [(FQ).symm_apply_apply] at hq
  exact hq.trans (facetAuthorResidualRotation_dilation A hP hInt t q).symm

@[reducible]
def facetAuthorResidualMulAction : MulAction T QW where
  smul := RW
  one_smul := facetAuthorResidualRotation_one A hP hInt
  mul_smul := facetAuthorResidualRotation_mul A hP hInt

theorem facetAuthorResidualRotation_contMDiff :
    letI := TA
    letI := AQ
    ContMDiff ((It).prod Iq) Iq ∞ (fun p : T × QW ↦ RW p.1 p.2) := by
  letI := TA
  letI := AQ
  letI := ZQ
  have hF : ContMDiff Iq Iq ∞ (FQ : QW → QZ) := (DF).contMDiff
  have hF' : ContMDiff Iq Iq ∞ ((FQ).symm : QZ → QW) := (DF).symm.contMDiff
  have h1 : ContMDiff ((It).prod Iq) It ∞ (Prod.fst : T × QW → T) := contMDiff_fst
  have h2 : ContMDiff ((It).prod Iq) Iq ∞ (Prod.snd : T × QW → QW) := contMDiff_snd
  let f : T × QW → T × QZ := fun p ↦ (p.1,FQ p.2)
  let z : T × QZ → QZ := fun p ↦ RZ p.1 p.2
  let g : QZ → QW := (FQ).symm
  have hf2 : ContMDiff ((It).prod Iq) Iq ∞ (fun p : T × QW ↦ FQ p.2) := hF.comp h2
  have hprod : ContMDiff ((It).prod Iq) ((It).prod Iq) ∞ f := h1.prodMk hf2
  have hz : ContMDiff ((It).prod Iq) Iq ∞ z :=
    facetActualResidualRotation_contMDiff A hP hInt
  have hzf : ContMDiff ((It).prod Iq) Iq ∞ (z ∘ f) := hz.comp hprod
  have hgf : ContMDiff ((It).prod Iq) Iq ∞ (g ∘ (z ∘ f)) := hF'.comp hzf
  change ContMDiff ((It).prod Iq) Iq ∞ (g ∘ (z ∘ f))
  exact hgf

theorem facetAuthorResidualMulAction_contMDiffSMul :
    letI := TA
    letI := AQ
    letI := facetAuthorResidualMulAction A hP hInt
    ContMDiffSMul It Iq ∞ T QW := by
  letI := TA
  letI := AQ
  letI := facetAuthorResidualMulAction A hP hInt
  exact ⟨facetAuthorResidualRotation_contMDiff A hP hInt⟩

theorem facetAuthorResidualRotation_fixed_contMDiff (t : T) :
    letI := AQ
    ContMDiff Iq Iq ∞ (RW t) := by
  letI := TA
  letI := AQ
  have h : ContMDiff ((It).prod Iq) Iq ∞ (uncurry RW) :=
    facetAuthorResidualRotation_contMDiff A hP hInt
  exact ContMDiff.curry_right (f := RW) h (x := t)

theorem facetAuthorResidualRotation_orbit_contMDiff (q : QW) :
    letI := TA
    letI := AQ
    ContMDiff It Iq ∞ (fun t : T ↦ RW t q) := by
  letI := TA
  letI := AQ
  have h : ContMDiff ((It).prod Iq) Iq ∞ (uncurry RW) :=
    facetAuthorResidualRotation_contMDiff A hP hInt
  exact ContMDiff.curry_left (f := RW) h (y := q)

#print axioms facetAuthorResidualRotation_dilation
#print axioms facetAuthorResidualRotation_comp
#print axioms facetAuthorResidualRotation_project
#print axioms facetAuthorResidualRotation_of_lift
#print axioms facetAuthorResidualRotation_one
#print axioms facetAuthorResidualRotation_mul
#print axioms facetAuthorResidualRotation_unique
#print axioms facetAuthorResidualMulAction
#print axioms facetAuthorResidualRotation_contMDiff
#print axioms facetAuthorResidualMulAction_contMDiffSMul
#print axioms facetAuthorResidualRotation_fixed_contMDiff
#print axioms facetAuthorResidualRotation_orbit_contMDiff
end CannasHarness.Chapter29ActualFacetAuthorResidualTorus
