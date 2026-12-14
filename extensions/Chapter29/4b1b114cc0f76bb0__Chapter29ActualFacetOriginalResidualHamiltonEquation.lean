import CannasHarness.Chapter29ActualFacetFullAffineHamiltonian
import CannasHarness.Chapter29ActualFacetOriginalResidualGeneratorTransport
import CannasHarness.Chapter29ActualFacetOriginalResidualMomentSmooth
import CannasHarness.Chapter29ActualFacetOriginalReducedSymplectic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section

open Set Function
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29ActualFacetOriginalResidualHamiltonEquation
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSmooth
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSplit
open CannasHarness.Chapter29ActualFacetBookCharacteristicLinear
open CannasHarness.Chapter29ActualFacetOriginalZeroCharacteristic
open CannasHarness.Chapter29ActualFacetOriginalReducedBilinear
open CannasHarness.Chapter29ActualFacetReducedNativeSmoothClosed
open CannasHarness.Chapter29ActualFacetFullPhaseNormalJet
open CannasHarness.Chapter29ActualFacetFullPeriodAmbientOrbitJet
open CannasHarness.Chapter29ActualFacetOriginalResidualGeneratorTransport
open CannasHarness.Chapter29ActualFacetOriginalResidualMomentDescends
open CannasHarness.Chapter29ActualFacetOriginalResidualMomentSmooth
open CannasHarness.Chapter29ActualFacetFullAffineHamiltonian

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P) (hP : IsCompact P)

local notation "Z" => facetLevel A
local notation "Q" => facetQuotient A
local notation "Vg" => (↥A.indices → ℝ)
local notation "Vt" => (K → ℝ)
local notation "Et" => CircleProductModel K
local notation "Eamb" => (↥A.indices → ℂ)
local notation "Ez" => facetZeroModel A
local notation "Ered" => (K → ℂ)
local notation "Vstar" => (Vt →L[ℝ] ℝ)
local notation "Tstar" => (Et →L[ℝ] ℝ)
local notation "Ia" => 𝓘(ℝ,Eamb)
local notation "Iz" => 𝓘(ℝ,Ez)
local notation "Iq" => 𝓘(ℝ,Ered)
local notation "Ir" => 𝓘(ℝ,ℝ)
local notation "Ist" => 𝓘(ℝ,Tstar)
local notation "π" => facetActualOrbitProject A
local notation "Inc" => facetZeroAmbientInclusion A
local notation "Jt" => facetStockPeriodLieEquiv K
local notation "B" => facetRealNormalCLM A
local notation "μ" => facetActualResidualMoment A hP
local notation "Vel" => facetActualStockPeriodAmbientVelocity A
local notation "Jet" => facetFullAffineValueJet A

/-- The same physical covector expressed in the dual of the actual
stock tangent space at the unit, by the true period-one frame. -/
def facetActualResidualNativeMoment (q : Q) : Tstar :=
  (Jt).arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ) (μ q)

local notation "μN" => facetActualResidualNativeMoment A hP

theorem facetActualResidualNativeMoment_eval (q : Q) (u : Et) :
    μN q u = μ q ((Jt).symm u) := rfl

theorem facetActualResidualNativeMoment_on_period (q : Q) (u : Vt) :
    μN q (Jt u) = μ q u := by
  rw [facetActualResidualNativeMoment_eval,(Jt).symm_apply_apply]

/-- Each physical component pulled to the original level is precisely
the original affine pairing of the ambient retained coordinates. -/
theorem facetActualResidualNativeMoment_full_pullback (a : Vg) :
    (fun q : Q ↦ μN q (Jt (B a))) ∘ π =
      (fun z : Eamb ↦ facetAffineValue A z a) ∘ Inc := by
  funext z
  exact (facetActualResidualNativeMoment_on_period A hP (π z) (B a)).trans
    (facetActualResidualMoment_project_realNormal A hP z a)

variable (hInt : FacetVertexActiveIntegerReadouts A)
local notation "hV" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "ZA" => facetZeroNativeChartedSpace A hP hV
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "D" => facetActualStockPeriodLevelOrbitJet A hP hInt
local notation "X" => facetActualResidualNativeGenerator A hP hInt
local notation "Ω" => facetActualReducedNativeForm A hP hInt
local notation "β" => facetZeroNativeBookRestrictedBilinear A hP hInt
local notation "BQ" => facetActualReducedBilinear A hP hInt

theorem facetActualResidualNativeMoment_contMDiff :
    letI := QA
    ContMDiff Iq Ist ∞ μN := by
  letI := QA
  let L : Vstar ≃L[ℝ] Tstar := (Jt).arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hL : ContMDiff 𝓘(ℝ,Vstar) Ist ∞ L := L.contDiff.contMDiff
  exact hL.comp (facetActualResidualMoment_contMDiff A hP hInt)

theorem facetActualResidualNativeComponent_contMDiff (u : Et) :
    letI := QA
    ContMDiff Iq Ir ∞ (fun q : Q ↦ μN q u) := by
  letI := QA
  let e : Tstar →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ u
  have he : ContMDiff Ist Ir ∞ e := e.contDiff.contMDiff
  exact he.comp (facetActualResidualNativeMoment_contMDiff A hP hInt)

/-- Native derivative of the true reduced component pulled back by
the literal quotient projection, with its original signed affine jet. -/
theorem facetActualResidualNativeComponent_project_jet (z : Z) (a : Vg) (w : Ez) :
    letI := ZA
    letI := QA
    (mfderiv Iq Ir (fun q : Q ↦ μN q (Jt (B a))) (π z) : Ered →L[ℝ] ℝ)
      ((mfderiv Iz Iq π z : Ez →L[ℝ] Ered) w) =
      Jet z.val a ((mfderiv Iz Ia Inc z : Ez →L[ℝ] Eamb) w) := by
  letI := ZA
  letI := QA
  let f : Q → ℝ := fun q ↦ μN q (Jt (B a))
  let g : Eamb → ℝ := fun y ↦ facetAffineValue A y a
  have hπ := ((facetActualOrbitProject_contMDiff A hP hInt) z).mdifferentiableAt (by simp)
  have hj := ((facetZeroAmbientInclusion_contMDiff A hP hV) z).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt Iq Ir f (π z) :=
    ((facetActualResidualNativeComponent_contMDiff A hP hInt (Jt (B a))) (π z)).mdifferentiableAt (by simp)
  have hg : HasMFDerivAt Ia Ir g (Inc z) (Jet z.val a) :=
    (facetFullAffineValue_hasFDerivAt A z.val a).hasMFDerivAt
  have hL := mfderiv_comp_apply z hf hπ w
  have hEq : f ∘ π = g ∘ Inc := facetActualResidualNativeMoment_full_pullback A hP a
  rw [hEq] at hL
  exact hL.symm.trans (DFunLike.congr_fun (hg.comp z hj.hasMFDerivAt).mfderiv w)

/-- The actual Hamiltonian identity for every full native residual
Lie vector and every native tangent of the original quotient.
Both slots are lifted via the true quotient tangent; the sign is
computed from the exact ambient normalization, not imposed. -/
theorem facetActualResidualNativeHamiltonian_equation (u : Et) (q : Q) (v : Ered) :
    letI := QA
    (mfderiv Iq Ir (fun p : Q ↦ μN p u) q : Ered →L[ℝ] ℝ) v =
      Form.eval₂ Ω q (X q u) v := by
  letI := ZA
  letI := QA
  obtain ⟨z,rfl⟩ := Quotient.exists_rep q
  change (mfderiv Iq Ir (fun p : Q ↦ μN p u) (π z) : Ered →L[ℝ] ℝ) v =
    BQ (π z) (X (π z) u) v
  let dp : Ez →L[ℝ] Ered := mfderiv Iz Iq π z
  let dj : Ez →L[ℝ] Eamb := mfderiv Iz Ia Inc z
  obtain ⟨a,hA,hX,hVel⟩ := facetActualResidualNativeGenerator_allLieLift A hP hInt z u
  obtain ⟨w,hw⟩ := facetActualOrbitProject_mfderiv_surjective A hP hInt z v
  have hS (s : Et) : (mfderiv Iq Ir (fun p : Q ↦ μN p s) (π z) : Ered →L[ℝ] ℝ) (dp w) =
      (mfderiv Iq Ir (fun p : Q ↦ μN p s) (π z) : Ered →L[ℝ] ℝ) v :=
    congrArg (mfderiv Iq Ir (fun p : Q ↦ μN p s) (π z) : Ered →L[ℝ] ℝ) hw
  have hU := congrArg (fun s : Et ↦
    (mfderiv Iq Ir (fun p : Q ↦ μN p s) (π z) : Ered →L[ℝ] ℝ) (dp w)) hA
  have hD : (mfderiv Iq Ir (fun p : Q ↦ μN p u) (π z) : Ered →L[ℝ] ℝ) v =
      Jet z.val a (dj w) :=
    (hS u).symm.trans (hU.symm.trans (facetActualResidualNativeComponent_project_jet A hP hInt z a w))
  have hω : BQ (π z) (X (π z) u) v = Jet z.val a (dj w) := calc
    _ = BQ (π z) (dp (D z a)) (dp w) :=
      congrArg₂ (fun x y : Ered ↦ BQ (π z) x y) hX hw.symm
    _ = β z (D z a) w :=
      DFunLike.congr_fun (DFunLike.congr_fun (facetActualReducedBilinear_pullback A hP hInt z) (D z a)) w
    _ = facetBookAmbientTensorCLM A (dj (D z a)) (dj w) :=
      facetZeroNativeBookRestrictedBilinear_pullback A hP hInt z (D z a) w
    _ = facetBookAmbientTensorCLM A (Vel z.val a) (dj w) :=
      congrArg (fun e : Eamb ↦ facetBookAmbientTensorCLM A e (dj w)) hVel
    _ = _ := facetActualFullAmbientBookHamiltonian A z.val (dj w) a
  exact hD.trans hω.symm

#print axioms facetActualResidualNativeMoment_eval
#print axioms facetActualResidualNativeMoment_on_period
#print axioms facetActualResidualNativeMoment_full_pullback
#print axioms facetActualResidualNativeMoment_contMDiff
#print axioms facetActualResidualNativeComponent_contMDiff
#print axioms facetActualResidualNativeComponent_project_jet
#print axioms facetActualResidualNativeHamiltonian_equation
end CannasHarness.Chapter29ActualFacetOriginalResidualHamiltonEquation
