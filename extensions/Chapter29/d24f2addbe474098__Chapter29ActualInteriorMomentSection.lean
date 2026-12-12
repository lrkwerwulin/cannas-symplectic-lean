import CannasHarness.Chapter29OriginalLevelPathConnected
import CannasHarness.Chapter28StrictSelectedFacet
import CannasHarness.Chapter28ActualNativeLocalFormTransport
import CannasHarness.Chapter29PredicateLevelNativeMaps
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology TopologicalSpace Function
open scoped Manifold ContDiff
namespace CannasHarness.Chapter29ActualInteriorMomentSection
open CannasHarness.Chapter29OriginalLevelPathConnected
open CannasHarness.Chapter28StrictSelectedFacet
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29PredicateLevelNativeMaps
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29KernelZeroNativeTangentData
open CannasHarness.Chapter29OriginalZeroNativeTangents
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter28ActualNativeLocalFormTransport
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension

attribute [local instance] actualKernelDualNorm actualKernelDualNormedSpace

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))

local notation "C0" => (D→L[ℝ]ℝ)
local notation "U0" => (⟨interior P,isOpen_interior⟩ : Opens C0)
local notation "A0" => S.indices→ℂ
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "pi0" => actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S
local notation "HN" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts)
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "HQ" => EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-Module.finrank ℝ HN))
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

/-- The original nonnegative square-root level section restricted to
the genuine interior, on the inherited open-subtype manifold. -/
def actualInteriorSqrtLevelSection (p : U0) : Z :=
  actualOriginalSqrtLevelSection Gamma normal bounds P S ⟨p.val,interior_subset p.property⟩

local notation "sZ" => actualInteriorSqrtLevelSection Gamma normal bounds P S

theorem actualInteriorSqrtLevelSection_contMDiff :
    letI := (B0).chartedSpace
    ContMDiff 𝓘(ℝ,C0) 𝓘(ℝ,HZ) ∞ sZ := by
  letI := (B0).chartedSpace
  apply predicateLevelMap_contMDiff
    (fun x↦(actualContinuousKernelMoment_zero_iff Gamma normal bounds S.indices x).symm)
    (fun z↦actualKernelMomentDifferential Gamma normal S.indices z.val)
    (actualZeroNativeChartFamily Gamma normal bounds S.indices
      (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts))
    (actualZeroNativeCoordinateFamily Gamma normal bounds S.indices
      (actualOriginalZeroRegularity Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts))
    𝓘(ℝ,C0) sZ
  apply contMDiff_pi_space.mpr
  intro i p
  let e : C0→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ (normal i.val).val
  let f : U0→ℝ := fun x↦2*(bounds i.val-e x.val)
  have hp := actual_interior_point_strict_on_selected
    (actualOriginalNormalEvaluation Gamma normal) bounds P S p.val p.property i.val i.property
  change p.val (normal i.val).val<bounds i.val at hp
  have hpos : f p≠0 := mul_ne_zero (by norm_num) (sub_pos.mpr hp).ne'
  have hf' : ContDiff ℝ ∞ (fun x : C0↦2*(bounds i.val-e x)) :=
    contDiff_const.mul (contDiff_const.sub e.contDiff)
  have hf : ContMDiff 𝓘(ℝ,C0) 𝓘(ℝ,ℝ) ∞ f := hf'.contMDiff.comp contMDiff_subtype_val
  have h : ContMDiffAt 𝓘(ℝ,C0) 𝓘(ℝ,ℝ) ∞ (Real.sqrt∘f) p :=
    (Real.contDiffAt_sqrt hpos).contMDiffAt.comp p hf.contMDiffAt
  exact (Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp p h)

/-- SAME canonical quotient, true original smooth square-root
section on the open interior and exact moment right inverse. -/
def actualInteriorMomentSection : U0→Q0 := pi0 ∘ sZ
local notation "sQ" => actualInteriorMomentSection Gamma normal bounds Z0 P S

theorem actualInteriorMomentSection_contMDiff :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ContMDiff 𝓘(ℝ,C0) 𝓘(ℝ,HQ) ∞ sQ := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  exact (actualOriginalZeroQuotientProjection_contMDiff Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts).comp
    (actualInteriorSqrtLevelSection_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts)

theorem actualInteriorMomentSection_rightInverse (p : U0) : muQ (sQ p)=p.val := by
  rw [show sQ p=pi0 (sZ p) from rfl,actualOriginalResidualMoment_projection]
  have hP : ∀i∈S.indices,p.val (normal i).val≤bounds i := by
    have h := (congrArg (fun D : Set C0↦p.val∈D) S.carrier).mp (interior_subset p.property)
    exact h
  exact actualResidualAmbientMoment_eq_of_norms Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
    (sZ p).val p.val (actualMomentLevelPoint_squared_norm Gamma normal bounds S.indices p.val hP)

/-- Every true INTERIOR moment value has an actual smooth right
inverse and a genuine surjective native moment derivative at its
chosen square-root orbit. No regular-value witness is supplied. -/
theorem actualInteriorMomentSection_native_submersion (p : U0) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    Surjective (mfderiv 𝓘(ℝ,HQ) 𝓘(ℝ,C0) muQ (sQ p) : HQ→L[ℝ]C0) := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  have hs := actualInteriorMomentSection_contMDiff Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts
  have hMu := actualOriginalResidualMoment_contMDiff Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts
  have hE : muQ∘sQ=(Subtype.val : U0→C0) := funext
    (actualInteriorMomentSection_rightInverse Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts)
  have h := mfderiv_comp p (hMu.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  change (mfderiv 𝓘(ℝ,C0) 𝓘(ℝ,C0) (muQ∘sQ) p : C0→L[ℝ]C0)=
    (mfderiv 𝓘(ℝ,HQ) 𝓘(ℝ,C0) muQ (sQ p) : HQ→L[ℝ]C0).comp
    (mfderiv 𝓘(ℝ,C0) 𝓘(ℝ,HQ) sQ p : C0→L[ℝ]HQ) at h
  rw [hE,actualNativeOpenSubtype_mfderiv U0 p] at h
  intro v
  exact ⟨mfderiv 𝓘(ℝ,C0) 𝓘(ℝ,HQ) sQ p v,
    (congrArg (fun T : C0→L[ℝ]C0↦T v) h).symm⟩

end CannasHarness.Chapter29ActualInteriorMomentSection
