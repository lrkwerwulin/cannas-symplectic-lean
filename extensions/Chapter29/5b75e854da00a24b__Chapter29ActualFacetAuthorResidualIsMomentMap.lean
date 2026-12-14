import CannasHarness.Chapter29ActualFacetAuthorResidualMoment
import CannasHarness.Chapter29ActualFacetAuthorFullAffineHamiltonian
import CannasHarness.Chapter29ActualFacetAuthorReducedNativeForm
import CannasHarness.Chapter29ActualFacetAuthorZeroInclusion
import CannasHarness.Chapter29ActualFacetOriginalResidualIsMomentMap

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section

open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetAuthorResidualIsMomentMap
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29FiniteFacetSupportPolar
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalReducedSymplectic
open CannasHarness.Chapter29ActualFacetReducedNativeSmoothClosed
open CannasHarness.Chapter29ActualFacetOriginalResidualTorusDescends
open CannasHarness.Chapter29ActualFacetOriginalResidualSymplectic
open CannasHarness.Chapter29ActualFacetFullPhaseNormalJet
open CannasHarness.Chapter29ActualFacetOriginalResidualGeneratorTransport
open CannasHarness.Chapter29ActualFacetOriginalResidualHamiltonEquation
open CannasHarness.Chapter29ActualFacetOriginalResidualIsMomentMap
open CannasHarness.Chapter29ActualFacetAuthorLinearDilation
open CannasHarness.Chapter29ActualFacetAuthorLevelDilation
open CannasHarness.Chapter29ActualFacetAuthorOrbitDilation
open CannasHarness.Chapter29ActualFacetAuthorZeroAtlas
open CannasHarness.Chapter29ActualFacetAuthorZeroInclusion
open CannasHarness.Chapter29ActualFacetAuthorQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetAuthorQuotientProjection
open CannasHarness.Chapter29AuthorReducedNativePullbackCalculus
open CannasHarness.Chapter29ActualFacetAuthorReducedNativeForm
open CannasHarness.Chapter29ActualFacetAuthorResidualTorus
open CannasHarness.Chapter29ActualFacetAuthorResidualMoment
open CannasHarness.Chapter29ActualFacetAuthorFullAffineHamiltonian

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
  (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)
local notation "T" => (K → Circle)
local notation "Vg" => (↥A.indices → ℝ)
local notation "Vt" => (K → ℝ)
local notation "Et" => CircleProductModel K
local notation "Tstar" => (Et →L[ℝ] ℝ)
local notation "EA" => (↥A.indices → ℂ)
local notation "EL" => facetZeroModel A
local notation "EM" => (K → ℂ)
local notation "Ia" => 𝓘(ℝ,EA)
local notation "Il" => 𝓘(ℝ,EL)
local notation "Iq" => 𝓘(ℝ,EM)
local notation "It" => 𝓘(ℝ,Et)
local notation "Ir" => 𝓘(ℝ,ℝ)
local notation "Ist" => 𝓘(ℝ,Tstar)
local notation "W" => facetAuthorLevel A
local notation "QW" => facetAuthorQuotient A
local notation "QZ" => facetQuotient A
local notation "FQ" => facetAuthorQuotientHomeomorph A
local notation "DF" => facetAuthorQuotientDiffeomorph A hP hInt
local notation "RW" => facetAuthorResidualRotation A hP hInt
local notation "RZ" => facetActualResidualRotation A hP hInt
local notation "ΩW" => facetAuthorReducedNativeForm A hP hInt
local notation "ΩZ" => facetActualReducedNativeForm A hP hInt
local notation "WF" => facetAuthorReducedNativeSymplecticForm A hP hInt
local notation "μW" => facetAuthorResidualMoment A hP
local notation "μNZ" => facetActualResidualNativeMoment A hP
local notation "ΨZ" => facetActualResidualOriginalSmoothAction A hP hInt
local notation "Jt" => facetStockPeriodLieEquiv K
local notation "πw" => facetAuthorOrbitProjection A
local notation "jw" => facetAuthorZeroAmbientInclusion A
local notation "B" => facetRealNormalCLM A
local notation "JW" => facetAuthorFullAffineValueJet A
local notation "hV" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "WA" => facetAuthorZeroChartedSpace A hP hV
local notation "AQ" => facetAuthorQuotientNativeChartedSpace A hP hInt
local notation "AM" => facetAuthorQuotientNative_isManifold A hP hInt
local notation "ZQ" => facetQuotientOriginalChartedSpace A hP hInt
local notation "ZM" => facetQuotientOriginal_isManifold A hP hInt
local notation "TA" => standardCircleProductChartedSpace K
local notation "TM" => standardCircleProductIsManifold K

/-- Preservation of the actual reduced author two-form by every
true residual rotation on the author's own quotient. -/
theorem facetAuthorResidualRotation_preserves_form (t : T) :
    letI := AQ
    Form.pullback (E := EM) (F := EM) (RW t) ΩW = ΩW := by
  letI := AQ
  letI := ZQ
  have hF : ContMDiff Iq Iq ∞ (FQ : QW → QZ) := (DF).contMDiff
  have hW := facetAuthorResidualRotation_fixed_contMDiff A hP hInt t
  have hZ := facetActualResidualRotation_fixed_contMDiff A hP hInt t
  change Form.pullback (E := EM) (F := EM) (RW t)
      (Form.pullback (E := EM) (F := EM) (FQ : QW → QZ) ΩZ) =
    Form.pullback (E := EM) (F := EM) (FQ : QW → QZ) ΩZ
  rw [authorReduced_pullback_comp hW hF,facetAuthorResidualRotation_comp,
    ← authorReduced_pullback_comp hF hZ,facetActualResidualRotation_preserves_originalForm A hP hInt]

def facetAuthorResidualSmoothAction :
    letI := TA
    letI := AQ
    SmoothAction Et T EM QW := by
  letI := TA
  letI := AQ
  exact ⟨RW,facetAuthorResidualRotation_one A hP hInt,
    facetAuthorResidualRotation_mul A hP hInt,facetAuthorResidualRotation_contMDiff A hP hInt⟩

local notation "ΨW" => facetAuthorResidualSmoothAction A hP hInt

theorem facetAuthorResidualSmoothAction_isSymplectic :
    letI := TA
    letI := TM
    letI := AQ
    letI := AM
    (ΨW).IsSymplectic WF := by
  letI := TA
  letI := TM
  letI := AQ
  letI := AM
  intro t
  exact facetAuthorResidualRotation_preserves_form A hP hInt t

/-- The actual derivative of the author orbit map at the same group
unit is intertwined in every native Lie algebra direction. -/
theorem facetAuthorResidualFundamental_dilation (u : Et) (q : QW) :
    letI := TA
    letI := TM
    letI := AQ
    letI := AM
    letI := ZQ
    letI := ZM
    (mfderiv Iq Iq (FQ : QW → QZ) q : EM →L[ℝ] EM) ((ΨW).fundamental u q) =
      (ΨZ).fundamental u (FQ q) := by
  letI := TA
  letI := TM
  letI := AQ
  letI := AM
  letI := ZQ
  letI := ZM
  let ow : T → QW := fun t ↦ RW t q
  let oz : T → QZ := fun t ↦ RZ t (FQ q)
  have h0 : ow 1 = q := facetAuthorResidualRotation_one A hP hInt q
  have hOw : MDifferentiableAt It Iq ow 1 :=
    ((facetAuthorResidualRotation_orbit_contMDiff A hP hInt q) 1).mdifferentiableAt (by simp)
  have hF : MDifferentiableAt Iq Iq (FQ : QW → QZ) q :=
    ((DF).contMDiff q).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply_of_eq (x := (1 : T)) hF hOw h0 u
  have he : (FQ : QW → QZ) ∘ ow = oz :=
    funext (fun t ↦ facetAuthorResidualRotation_dilation A hP hInt t q)
  rw [he] at h
  exact h.symm

/-- The native Lie dual is read through the actual period-one derivative
frame of the original residual torus. -/
def facetAuthorResidualNativeMoment : QW → Tstar := μNZ ∘ FQ

local notation "μNW" => facetAuthorResidualNativeMoment A hP

theorem facetAuthorResidualNativeMoment_eval (q : QW) (u : Et) :
    μNW q u = μW q ((Jt).symm u) := rfl

theorem facetAuthorResidualNativeMoment_on_period (q : QW) (u : Vt) :
    μNW q (Jt u) = μW q u := by
  rw [facetAuthorResidualNativeMoment_eval,(Jt).symm_apply_apply]

theorem facetAuthorResidualNativeMoment_contMDiff :
    letI := AQ
    ContMDiff Iq Ist ∞ μNW := by
  letI := AQ
  letI := ZQ
  have hF : ContMDiff Iq Iq ∞ (FQ : QW → QZ) := (DF).contMDiff
  change ContMDiff Iq Ist ∞ (μNZ ∘ FQ)
  exact (facetActualResidualNativeMoment_contMDiff A hP hInt).comp hF

theorem facetAuthorResidualNativeComponent_contMDiff (u : Et) :
    letI := AQ
    ContMDiff Iq Ir ∞ (fun p : QW ↦ μNW p u) := by
  letI := AQ
  letI := ZQ
  let f : QZ → ℝ := fun x ↦ μNZ x u
  have hF : ContMDiff Iq Iq ∞ (FQ : QW → QZ) := (DF).contMDiff
  have hf : ContMDiff Iq Ir ∞ f := facetActualResidualNativeComponent_contMDiff A hP hInt u
  change ContMDiff Iq Ir ∞ (f ∘ FQ)
  exact hf.comp hF

/-- The literal original affine moment pulled back to the literal
zero-level projection, with the actual real normal map. -/
theorem facetAuthorResidualNativeMoment_full_pullback (a : Vg) :
    (fun q : QW ↦ μNW q (Jt (B a))) ∘ πw =
      (fun u : EA ↦ facetAuthorAffineValue A u a) ∘ jw := by
  funext w
  exact (facetAuthorResidualNativeMoment_on_period A hP (πw w) (B a)).trans
    (facetAuthorResidualMoment_project_realNormal A hP w a)

/-- On every actual zero-level tangent, the native pullback derivative
is the differentiated literal negative π-square, in all ambient phase lifts. -/
theorem facetAuthorResidualNativeComponent_project_jet (w : W) (a : Vg) (v : EL) :
    letI := WA
    letI := AQ
    (mfderiv Iq Ir (fun q : QW ↦ μNW q (Jt (B a))) (πw w) : EM →L[ℝ] ℝ)
      ((mfderiv Il Iq πw w : EL →L[ℝ] EM) v) =
    JW w.val a ((mfderiv Il Ia jw w : EL →L[ℝ] EA) v) := by
  letI := WA
  letI := AQ
  let f : QW → ℝ := fun q ↦ μNW q (Jt (B a))
  let g : EA → ℝ := fun y ↦ facetAuthorAffineValue A y a
  have hp := ((facetAuthorOrbitProjection_contMDiff A hP hInt) w).mdifferentiableAt (by simp)
  have hj := ((facetAuthorZeroAmbientInclusion_contMDiff A hP hV) w).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt Iq Ir f (πw w) :=
    ((facetAuthorResidualNativeComponent_contMDiff A hP hInt (Jt (B a))) (πw w)).mdifferentiableAt (by simp)
  have hg : HasMFDerivAt Ia Ir g (jw w) (JW w.val a) :=
    (facetAuthorFullAffineValue_hasFDerivAt A w.val a).hasMFDerivAt
  have h := mfderiv_comp_apply w hf hp v
  have he : f ∘ πw = g ∘ jw := facetAuthorResidualNativeMoment_full_pullback A hP a
  rw [he] at h
  exact h.symm.trans (DFunLike.congr_fun (hg.comp w hj.hasMFDerivAt).mfderiv v)

/-- Actual canonical Hamilton equation for all native Lie vectors on
the same w quotient, transported by the actual symplectomorphism. -/
theorem facetAuthorResidualNativeHamiltonian_equation (u : Et) (q : QW) (v : EM) :
    letI := TA
    letI := TM
    letI := AQ
    letI := AM
    (mfderiv Iq Ir (fun p : QW ↦ μNW p u) q : EM →L[ℝ] ℝ) v =
      Form.eval₂ (WF).form q ((ΨW).fundamental u q) v := by
  letI := TA
  letI := TM
  letI := AQ
  letI := AM
  letI := ZQ
  letI := ZM
  let dF : EM →L[ℝ] EM := mfderiv Iq Iq (FQ : QW → QZ) q
  let f : QZ → ℝ := fun p ↦ μNZ p u
  have hF : MDifferentiableAt Iq Iq (FQ : QW → QZ) q :=
    ((DF).contMDiff q).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt Iq Ir f (FQ q) :=
    ((facetActualResidualNativeComponent_contMDiff A hP hInt u) (FQ q)).mdifferentiableAt (by simp)
  have hD := mfderiv_comp_apply q hf hF v
  have hX := facetAuthorResidualFundamental_dilation A hP hInt u q
  change dF ((ΨW).fundamental u q) = (ΨZ).fundamental u (FQ q) at hX
  change (mfderiv Iq Ir (f ∘ FQ) q : EM →L[ℝ] ℝ) v =
    Form.eval₂ ΩW q ((ΨW).fundamental u q) v
  rw [facetAuthorReducedNativeForm_eval]
  change (mfderiv Iq Ir (f ∘ FQ) q : EM →L[ℝ] ℝ) v =
    Form.eval₂ ΩZ (FQ q) (dF ((ΨW).fundamental u q)) (dF v)
  rw [hX,facetActualResidualOriginalSmoothAction_fundamental]
  exact hD.trans (facetActualResidualNativeHamiltonian_equation A hP hInt u (FQ q) (dF v))

/-- The author's actual residual torus and its literal moment satisfy
the textbook Definition 22.1 on the exact §29 quotient. -/
theorem facetAuthorResidualIsMomentMap :
    letI := TA
    letI := TM
    letI := AQ
    letI := AM
    IsMomentMap ΨW WF μNW := by
  letI := TA
  letI := TM
  letI := AQ
  letI := AM
  refine ⟨facetAuthorResidualNativeMoment_contMDiff A hP hInt,?_,?_⟩
  · intro u q v
    exact facetAuthorResidualNativeHamiltonian_equation A hP hInt u q v
  · intro t q u
    rw [facetActualStockTorus_adjointAtOne]
    change μNW (RW t q) u = μNW q u
    rw [facetAuthorResidualNativeMoment_eval,facetAuthorResidualNativeMoment_eval,
      facetAuthorResidualMoment_invariant]

theorem facetAuthorResidualIsHamiltonian :
    letI := TA
    letI := TM
    letI := AQ
    letI := AM
    (ΨW).IsHamiltonian WF := by
  letI := TA
  letI := TM
  letI := AQ
  letI := AM
  exact ⟨facetAuthorResidualSmoothAction_isSymplectic A hP hInt,μNW,
    facetAuthorResidualIsMomentMap A hP hInt⟩

#print axioms facetAuthorResidualRotation_preserves_form
#print axioms facetAuthorResidualSmoothAction_isSymplectic
#print axioms facetAuthorResidualFundamental_dilation
#print axioms facetAuthorResidualNativeMoment_eval
#print axioms facetAuthorResidualNativeMoment_on_period
#print axioms facetAuthorResidualNativeMoment_contMDiff
#print axioms facetAuthorResidualNativeComponent_contMDiff
#print axioms facetAuthorResidualNativeMoment_full_pullback
#print axioms facetAuthorResidualNativeComponent_project_jet
#print axioms facetAuthorResidualNativeHamiltonian_equation
#print axioms facetAuthorResidualIsMomentMap
#print axioms facetAuthorResidualIsHamiltonian
end CannasHarness.Chapter29ActualFacetAuthorResidualIsMomentMap
