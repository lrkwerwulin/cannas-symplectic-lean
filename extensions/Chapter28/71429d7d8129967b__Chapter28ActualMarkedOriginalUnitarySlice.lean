import CannasHarness.Chapter28ActualMarkedHaarInvariantPolar
import CannasHarness.Chapter28NativeHermitianUnitaryLift

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28ActualMarkedOriginalUnitarySlice
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27InvariantMetric
open CannasHarness.Smooth.Ch27MetricCopy
open CannasHarness.Chapter28ActualMarkedHaarSliceForm
open CannasHarness.Chapter28ActualHaarInvariantTransverseCutoff
open CannasHarness.Chapter28ActualMarkedHaarInvariantPolar
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter28NativeHermitianUnitaryLift

variable {W H : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [Group H] [TopologicalSpace H] [CompactSpace H] [IsTopologicalGroup H]
variable (ρ : H→*(W≃L[ℝ]W)) (hρ : Continuous (fun g : H↦(ρ g).toContinuousLinearMap))
variable (B : BilinForm ℝ W) (ha : B.IsAlt) (hn : B.Nondegenerate)
local notation "F" => MetricCopy (actualHaarMetric ρ hρ)
local notation "e" => actualHaarNormalCoord ρ hρ

/-- The unitary carrier is built from the actual form and the
verified compatible equivariant polar J, not a given complex
structure, inner product, or character witness. -/
def actualMarkedHaarHermitianData : NativeCompatibleHermitianData F where
  B := actualMarkedHaarSliceForm ρ hρ B
  J := (actualMarkedHaarSliceJ ρ hρ B).toLinearMap
  alternating := actualMarkedHaarSliceForm_alternating ρ hρ B ha
  square_neg := actualMarkedHaarSliceJ_square ρ hρ B ha hn
  compatible_symmetric := (actualMarkedHaarSliceJ_compatible ρ hρ B ha hn).1
  compatible_positive := (actualMarkedHaarSliceJ_compatible ρ hρ B ha hn).2

local notation "C" => actualMarkedHaarHermitianData ρ hρ B ha hn
local notation "U" => NativeHermitianModel (C)
variable (hB : ∀ (g : H)(u v : W),B (ρ g u) (ρ g v)=B u v)

/-- GENUINE unitary action of the whole actual marked stabilizer
on the very same real slice, seen through explicit metric and
Hermitian copies. No faithful linearization is assumed. -/
def actualMarkedNativeUnitaryRep : H→*(U≃ₗᵢ[ℂ]U) :=
  nativeHermitianUnitaryRepresentation C (actualMarkedHaarSliceRep ρ hρ)
    (fun h v↦(actualMarkedHaarSliceJ_commutes ρ hρ B ha hn hB h v).symm)
    (actualMarkedHaarSliceForm_invariant ρ hρ B hB)

local notation "Q" => actualMarkedNativeUnitaryRep ρ hρ B ha hn hB

/-- Actual old real coordinates, never an identity of arbitrary
norms. The underlying real vector representation is unchanged. -/
def actualMarkedHermitianOriginalCoordinates : U≃L[ℝ]W :=
  (nativeHermitianModelRealContinuousEquiv C).trans (e).symm

local notation "c" => actualMarkedHermitianOriginalCoordinates ρ hρ B ha hn

theorem actualMarkedNativeUnitaryRep_original (g : H) (u : U) : c (Q g u)=ρ g (c u) := by
  change (e).symm (e (ρ g ((e).symm u.down)))=ρ g ((e).symm u.down)
  rw [ContinuousLinearEquiv.symm_apply_apply]

/-- Exact original symplectic orientation is the imaginary part
of the actual normalized Hermitian metric, with no sign flip. -/
theorem actualMarkedHermitian_imag_original (u v : U) : (inner ℂ u v).im=B (c u) (c v) := rfl

theorem actualMarkedNativeUnitaryRep_faithful_iff :
    Injective Q ↔ Injective ρ := by
  constructor
  · intro h g k hGK
    apply h
    apply LinearIsometryEquiv.ext
    intro u
    apply (c).injective
    rw [actualMarkedNativeUnitaryRep_original,actualMarkedNativeUnitaryRep_original,hGK]
  · intro h g k hGK
    apply h
    apply ContinuousLinearEquiv.ext
    funext w
    obtain ⟨u,rfl⟩ := (c).surjective w
    have hg := actualMarkedNativeUnitaryRep_original ρ hρ B ha hn hB g u
    have hk := actualMarkedNativeUnitaryRep_original ρ hρ B ha hn hB k u
    rw [←hg,←hk,hGK]

/-- The calibrated real dimension of the original W gives the
actual complex dimension of this same unitary slice; no changed
underlying tangent or action is used. -/
theorem actualMarkedUnitarySlice_complex_dimension (k : ℕ) (hk : finrank ℝ W=2*k) :
    finrank ℂ U=k := by
  have h := Module.finrank_mul_finrank ℝ ℂ U
  rw [Complex.finrank_real_complex,(c).toLinearEquiv.finrank_eq,hk] at h
  omega


variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D H]

/-- Smoothness in the actual original group atlas persists
for every vector of the genuine unitary representation.
This is the derivative supplier for the true eigencharacters. -/
theorem actualMarkedNativeUnitaryRep_orbit_contMDiff
    (hρS : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,W→L[ℝ]W) ∞ (fun g : H↦(ρ g).toContinuousLinearMap))
    (u : U) :
    ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,U) ∞ (fun g : H↦Q g u) := by
  let Y := actualMarkedHermitianOriginalCoordinates ρ hρ B ha hn
  have hs : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,W) ∞ (fun g : H↦ρ g (Y u)) :=
    hρS.clm_apply contMDiff_const
  have hcomp : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,U) ∞ (fun g : H↦Y.symm (ρ g (Y u))) :=
    Y.symm.toContinuousLinearMap.contMDiff.comp hs
  have hEq : (fun g : H↦Y.symm (ρ g (Y u)))=(fun g : H↦Q g u) := by
    funext g
    apply Y.injective
    rw [Y.apply_symm_apply]
    exact (actualMarkedNativeUnitaryRep_original ρ hρ B ha hn hB g u).symm
  rwa [hEq] at hcomp

end CannasHarness.Chapter28ActualMarkedOriginalUnitarySlice
