import CannasHarness.Chapter29ActualFacetOriginalResidualTorusSmooth
import CannasHarness.Chapter29ActualFacetOriginalReducedSymplectic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 500000
noncomputable section

open Set Function
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter29ActualFacetOriginalResidualSymplectic
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetCoordinateLinearTransport
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetNativePhaseTangent
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
open CannasHarness.Chapter29ActualFacetVertexIntegralBasis
open CannasHarness.Chapter29ActualFacetZeroModelDimension
open CannasHarness.Chapter29ActualFacetZeroNativeAtlas
open CannasHarness.Chapter29ActualFacetZeroSmoothInclusion
open CannasHarness.Chapter29ActualFacetZeroSmoothCorestriction
open CannasHarness.Chapter29ActualFacetCompactOrbitQuotient
open CannasHarness.Chapter29ActualFacetOriginalQuotientNativeAtlas
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSmooth
open CannasHarness.Chapter29ActualFacetOriginalQuotientProjectionSplit
open CannasHarness.Chapter29ActualFacetBookCharacteristicLinear
open CannasHarness.Chapter29ActualFacetOriginalZeroCharacteristic
open CannasHarness.Chapter29ActualFacetOriginalReducedBilinear
open CannasHarness.Chapter29ActualFacetReducedNativeSmoothClosed
open CannasHarness.Chapter29ActualFacetOriginalReducedSymplectic
open CannasHarness.Chapter29ActualFacetOriginalResidualTorusDescends
open CannasHarness.Chapter29ActualFacetOriginalResidualTorusSmooth

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "Z" => facetLevel A
local notation "Q" => facetQuotient A
local notation "G" => (↥A.indices → Circle)
local notation "T" => (K → Circle)
local notation "Eamb" => (↥A.indices → ℂ)
local notation "Ez" => facetZeroModel A
local notation "Ered" => (K → ℂ)
local notation "Iz" => 𝓘(ℝ,Ez)
local notation "Ia" => 𝓘(ℝ,Eamb)
local notation "Iq" => 𝓘(ℝ,Ered)
local notation "It" => 𝓘(ℝ,CircleProductModel K)
local notation "Inc" => facetZeroAmbientInclusion A
local notation "π" => facetActualOrbitProject A
local notation "ρ" => facetLevelRotation A
local notation "b" => facetPhaseNormal A
local notation "L(" g ")" => facetPhaseLinear A g

/-- Full coordinate phases preserve the actual ambient real symplectic
tensor. These phases need not be in the kernel of the normal map. -/
theorem facetActualStockLinear_preserves_bookTensor (g : G) (u v : Eamb) :
    facetBookAmbientTensorCLM A (L(g) u) (L(g) v) = facetBookAmbientTensorCLM A u v := by
  simp only [facetBookAmbientTensorCLM_eval,facetPhaseLinear_value]
  congr 1
  unfold facetAmbientStandardTensor
  apply Finset.sum_congr rfl
  intro i _
  change ((g i : ℂ) * u i).re * ((g i : ℂ) * v i).im -
      ((g i : ℂ) * u i).im * ((g i : ℂ) * v i).re =
      (u i).re * (v i).im - (u i).im * (v i).re
  calc
    _ = Complex.normSq (g i : ℂ) * ((u i).re * (v i).im - (u i).im * (v i).re) := by
      rw [Complex.normSq_apply]
      simp only [Complex.mul_re,Complex.mul_im]
      ring
    _ = _ := by rw [Circle.normSq_coe,one_mul]

variable (hP : IsCompact P) (hInt : FacetVertexActiveIntegerReadouts A)

local notation "hV" => facetVertex_realIndependent_of_integerReadouts A hInt
local notation "ZA" => facetZeroNativeChartedSpace A hP hV
local notation "QA" => facetQuotientOriginalChartedSpace A hP hInt
local notation "QM" => facetQuotientOriginal_isManifold A hP hInt
local notation "TA" => standardCircleProductChartedSpace K
local notation "Ares" => facetActualResidualRotation A hP hInt
local notation "β" => facetZeroNativeBookRestrictedBilinear A hP hInt
local notation "BQ" => facetActualReducedBilinear A hP hInt
local notation "Ω" => facetActualReducedNativeForm A hP hInt

theorem facetActualStockLevelRotation_fixed_contMDiff (g : G) :
    letI := ZA
    ContMDiff Iz Iz ∞ (ρ g) := by
  letI := ZA
  apply (facetZero_contMDiff_iff_ambient A hP hV Iz (ρ g)).mpr
  change ContMDiff Iz Ia ∞ (L(g) ∘ Inc)
  exact (L(g)).contMDiff.comp (facetZeroAmbientInclusion_contMDiff A hP hV)

theorem facetActualStockLevelRotation_ambientJet (g : G) (x : Z) (u : Ez) :
    letI := ZA
    mfderiv Iz Ia Inc (ρ g x) (mfderiv Iz Iz (ρ g) x u) =
      L(g) (mfderiv Iz Ia Inc x u) := by
  letI := ZA
  have hρ := (facetActualStockLevelRotation_fixed_contMDiff A hP hInt g x).mdifferentiableAt (by simp)
  have hInc (z : Z) := (facetZeroAmbientInclusion_contMDiff A hP hV z).mdifferentiableAt (by simp)
  have hL : HasMFDerivAt Ia Ia (L(g)) (Inc x) (L(g)) :=
    (L(g)).hasFDerivAt.hasMFDerivAt
  have h₁ := mfderiv_comp_apply x (hInc (ρ g x)) hρ u
  have h₂ := mfderiv_comp_apply x hL.mdifferentiableAt (hInc x) u
  have he : Inc ∘ ρ g = L(g) ∘ Inc := rfl
  rw [he] at h₁
  have heval := congrArg (fun d : Eamb →L[ℝ] Eamb ↦ d (mfderiv Iz Ia Inc x u)) hL.mfderiv
  exact h₁.symm.trans (h₂.trans heval)

theorem facetActualStockLevelRotation_preserves_restriction (g : G) (x : Z) (u v : Ez) :
    letI := ZA
    β (ρ g x) (mfderiv Iz Iz (ρ g) x u) (mfderiv Iz Iz (ρ g) x v) = β x u v := by
  letI := ZA
  rw [facetZeroNativeBookRestrictedBilinear_pullback,facetZeroNativeBookRestrictedBilinear_pullback,
    facetActualStockLevelRotation_ambientJet A hP hInt g x u,
    facetActualStockLevelRotation_ambientJet A hP hInt g x v]
  exact facetActualStockLinear_preserves_bookTensor A g _ _

theorem facetActualResidualRotation_fixed_contMDiff (t : T) :
    letI := QA
    ContMDiff Iq Iq ∞ (Ares t) := by
  letI := TA
  letI := QA
  let f : T → Q → Q := Ares
  have h : ContMDiff ((It).prod Iq) Iq ∞ (uncurry f) :=
    facetActualResidualRotation_contMDiff A hP hInt
  exact ContMDiff.curry_right (f := f) h (x := t)

/-- Native differential of the exact residual equivariance square,
with any actual original stock lift. -/
theorem facetActualResidualRotation_mfderiv_project (g : G) (x : Z) (u : Ez) :
    letI := ZA
    letI := QA
    mfderiv Iq Iq (Ares (b g)) (π x) (mfderiv Iz Iq π x u) =
      mfderiv Iz Iq π (ρ g x) (mfderiv Iz Iz (ρ g) x u) := by
  letI := ZA
  letI := QA
  have hρ := (facetActualStockLevelRotation_fixed_contMDiff A hP hInt g x).mdifferentiableAt (by simp)
  have hπ (z : Z) := (facetActualOrbitProject_contMDiff A hP hInt z).mdifferentiableAt (by simp)
  have hΦ := (facetActualResidualRotation_fixed_contMDiff A hP hInt (b g) (π x)).mdifferentiableAt (by simp)
  have hh : Ares (b g) ∘ π = π ∘ ρ g := funext (facetActualResidualRotation_project A hP hInt g)
  have h₁ := mfderiv_comp_apply x hΦ (hπ x) u
  have h₂ := mfderiv_comp_apply x (hπ (ρ g x)) hρ u
  rw [hh] at h₁
  exact h₁.symm.trans h₂

theorem facetActualResidualRotation_preserves_originalForm_eval (t : T) (q : Q) (u v : Ered) :
    letI := QA
    Form.eval₂ Ω (Ares t q) (mfderiv Iq Iq (Ares t) q u) (mfderiv Iq Iq (Ares t) q v) =
      Form.eval₂ Ω q u v := by
  letI := ZA
  letI := QA
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  let m := facetQuotientActualMarkAt A hP hInt (π x)
  let g := CannasHarness.Chapter29ActualFacetMonomialRightInverse.facetActiveMonomialSection
    A m.vertex m.dual t
  have hg : b g = t :=
    CannasHarness.Chapter29ActualFacetMonomialRightInverse.facetActiveMonomialSection_rightInverse
      A m.vertex m.dual t
  obtain ⟨u₀,hu⟩ := facetActualOrbitProject_mfderiv_surjective A hP hInt x u
  obtain ⟨v₀,hv⟩ := facetActualOrbitProject_mfderiv_surjective A hP hInt x v
  let dp : (z : Z) → Ez →L[ℝ] Ered := fun z ↦ mfderiv Iz Iq π z
  let dz : (z : Z) → Ez →L[ℝ] Ez := fun z ↦ mfderiv Iz Iz (ρ g) z
  have hpull (z : Z) (a c : Ez) : BQ (π z) (dp z a) (dp z c) = β z a c :=
    DFunLike.congr_fun (DFunLike.congr_fun (facetActualReducedBilinear_pullback A hP hInt z) a) c
  let dq (s : T) : Ered →L[ℝ] Ered := mfderiv Iq Iq (Ares s) (π x)
  have hbase : Ares t (π x) = π (ρ g x) :=
    (congrArg (fun s : T ↦ Ares s (π x)) hg.symm).trans
      (facetActualResidualRotation_project A hP hInt g x)
  have hvel (a : Ez) : dq t (dp x a) = dp (ρ g x) (dz x a) :=
    (congrArg (fun s : T ↦ dq s (dp x a)) hg.symm).trans
      (facetActualResidualRotation_mfderiv_project A hP hInt g x a)
  have hu' : dq t u = dp (ρ g x) (dz x u₀) :=
    (congrArg (dq t) hu.symm).trans (hvel u₀)
  have hv' : dq t v = dp (ρ g x) (dz x v₀) :=
    (congrArg (dq t) hv.symm).trans (hvel v₀)
  change BQ (Ares t (π x)) (dq t u) (dq t v) = BQ (π x) u v
  calc
    _ = BQ (π (ρ g x)) (dq t u) (dq t v) :=
      congrArg (fun y : Q ↦ BQ y (dq t u) (dq t v)) hbase
    _ = BQ (π (ρ g x)) (dp (ρ g x) (dz x u₀)) (dp (ρ g x) (dz x v₀)) :=
      congrArg₂ (fun a c : Ered ↦ BQ (π (ρ g x)) a c) hu' hv'
    _ = β (ρ g x) (dz x u₀) (dz x v₀) := hpull (ρ g x) (dz x u₀) (dz x v₀)
    _ = β x u₀ v₀ := facetActualStockLevelRotation_preserves_restriction A hP hInt g x u₀ v₀
    _ = BQ (π x) (dp x u₀) (dp x v₀) := (hpull x u₀ v₀).symm
    _ = _ := congrArg₂ (fun a c : Ered ↦ BQ (π x) a c) hu hv

/-- This is preservation of the literal normalized, already accepted
reduced form, using dπ onto at the original representatives. -/
theorem facetActualResidualRotation_preserves_originalForm (t : T) :
    letI := QA
    Form.pullback (E := Ered) (F := Ered) (Ares t) Ω = Ω := by
  letI := QA
  funext q
  apply ContinuousAlternatingMap.ext
  intro v
  change BQ (Ares t q) (mfderiv Iq Iq (Ares t) q (v 0))
    (mfderiv Iq Iq (Ares t) q (v 1)) = BQ q (v 0) (v 1)
  exact facetActualResidualRotation_preserves_originalForm_eval A hP hInt t q (v 0) (v 1)

/-- Every fixed residual phase gives an actual diffeomorphism of the
unchanged native quotient; its inverse is the true inverse phase. -/
def facetActualResidualPhaseDiffeomorph (t : T) :
    letI := QA
    Diffeomorph Iq Iq Q Q ∞ := by
  letI := QA
  exact {
    toEquiv := {
      toFun := Ares t
      invFun := Ares t⁻¹
      left_inv := by
        intro q
        rw [← facetActualResidualRotation_mul,inv_mul_cancel,facetActualResidualRotation_one]
      right_inv := by
        intro q
        rw [← facetActualResidualRotation_mul,mul_inv_cancel,facetActualResidualRotation_one] }
    contMDiff_toFun := facetActualResidualRotation_fixed_contMDiff A hP hInt t
    contMDiff_invFun := facetActualResidualRotation_fixed_contMDiff A hP hInt t⁻¹ }

theorem facetActualResidualPhaseDiffeomorph_isSymplectomorphism (t : T) :
    letI := QA
    letI := QM
    IsSymplectomorphism (facetActualReducedNativeSymplecticForm A hP hInt)
      (facetActualReducedNativeSymplecticForm A hP hInt)
      (facetActualResidualPhaseDiffeomorph A hP hInt t) := by
  letI := QA
  letI := QM
  change Form.pullback (E := Ered) (F := Ered) (Ares t) Ω = Ω
  exact facetActualResidualRotation_preserves_originalForm A hP hInt t

#print axioms facetActualStockLinear_preserves_bookTensor
#print axioms facetActualStockLevelRotation_fixed_contMDiff
#print axioms facetActualStockLevelRotation_ambientJet
#print axioms facetActualStockLevelRotation_preserves_restriction
#print axioms facetActualResidualRotation_fixed_contMDiff
#print axioms facetActualResidualRotation_mfderiv_project
#print axioms facetActualResidualRotation_preserves_originalForm_eval
#print axioms facetActualResidualRotation_preserves_originalForm
#print axioms facetActualResidualPhaseDiffeomorph
#print axioms facetActualResidualPhaseDiffeomorph_isSymplectomorphism
end CannasHarness.Chapter29ActualFacetOriginalResidualSymplectic
