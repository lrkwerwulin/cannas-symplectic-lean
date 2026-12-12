import CannasHarness.Chapter29OriginalNativeOrbitCalibration
import CannasHarness.Chapter29OriginalZeroNativeSubmersion

/-! Actual kernel(dpi) equals the actual native orbit directions and
the radical of the original level-restricted omega0 tensor. No new
reduced differential form is claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29OriginalQuotientCharacteristic
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29KernelHamiltonianTensor
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalKernelCompactFreeAction
open CannasHarness.Chapter29OriginalKernelLieCalibration
open CannasHarness.Chapter29OriginalNativeOrbitCalibration
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29NativeLevelCharacteristicBridge
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalZeroNativeSubmersion
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))
local notation "N0" => OriginalNativeKernel Gamma normal Z0 S.indices
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "HN" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts)
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "HQ" => EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-Module.finrank ℝ HN))
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "psi" => actualOriginalKernelZeroSmoothAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "hfree" => actualOriginalKernelZeroSmoothAction_free Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "pi0" => actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

local notation "K0" => LinearMap.ker (actualOriginalRealNormalMap Gamma normal S.indices)
local notation "e0" => actualOriginalKernelLieEquiv Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

/-- The LITERAL native projection differential has exactly the range
of the ACTUAL native original orbit differential as its kernel. -/
theorem actualOriginalProjection_kernel_nativeOrbit (z : Z) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z).toLinearMap.ker=
      (mfderiv 𝓘(ℝ,HN) 𝓘(ℝ,HZ) (fun g : N0↦(psi).action g z) 1).toLinearMap.range := by
  letI := CSN
  letI := actualOriginalKernelLieGroup Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
  letI := (B0).chartedSpace
  letI := (B0).isManifold
  letI := CSQ
  let o : N0→Z := fun g↦(psi).action g z
  let O : HN→L[ℝ]HZ := mfderiv 𝓘(ℝ,HN) 𝓘(ℝ,HZ) o 1
  let T : HZ→L[ℝ]HQ := mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z
  have hFree (g : N0) (hg : (psi).action g z=z) : g=1 := by
    have hm : g∈(psi).stabilizer z := hg
    rw [actualOriginalKernelZeroSmoothAction_free Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z] at hm
    exact hm
  have hOinj : Function.Injective O := nativeOrbitDifferential_injective_of_free psi z hFree
  have hOsm : ContMDiff 𝓘(ℝ,HN) 𝓘(ℝ,HZ) ∞ o := (psi).smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hTsm := actualOriginalZeroQuotientProjection_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  have hConst : pi0∘o=(fun _ : N0↦pi0 z) := by
    funext g
    apply Quotient.sound
    exact ⟨g,rfl⟩
  have hd := mfderiv_comp (1 : N0) (hTsm.mdifferentiableAt (x := o 1) (by simp)) (hOsm.mdifferentiableAt (x := 1) (by simp))
  rw [hConst,mfderiv_const] at hd
  have ho1 : o 1=z := (psi).one z
  rw [ho1] at hd
  change (0 : HN→L[ℝ]HQ)=T.comp O at hd
  have hle : O.toLinearMap.range≤T.toLinearMap.ker := by
    rintro u ⟨X,rfl⟩
    change T (O X)=0
    exact (congrArg (fun A : HN→L[ℝ]HQ↦A X) hd).symm
  have hTsurj : Function.Surjective T := actualOriginalZero_projection_mfderiv_surjective Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z
  have hRank := T.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hTsurj,finrank_top] at hRank
  have hLE : Module.finrank ℝ HN≤Module.finrank ℝ HZ := LinearMap.finrank_le_finrank_of_injective hOinj
  have hQ : Module.finrank ℝ HQ=Module.finrank ℝ HZ-Module.finrank ℝ HN := finrank_euclideanSpace_fin
  have hKer : Module.finrank ℝ T.toLinearMap.ker=Module.finrank ℝ HN := by omega
  have hRO : Module.finrank ℝ O.toLinearMap.range=Module.finrank ℝ HN := LinearMap.finrank_range_of_inj hOinj
  exact (Submodule.eq_of_le_of_finrank_eq hle (hRO.trans hKer.symm)).symm

/-- Every actual vertical native tangent is precisely an ORIGINAL
real-normal kernel orbit velocity, with BOTH implications proved. -/
theorem actualOriginalProjection_kernel_realOrbit_iff (z : Z)
    (u : letI := (B0).chartedSpace;TangentSpace 𝓘(ℝ,HZ) z) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z u=0 ↔
      ∃v : K0,actualOriginalNativeFundamental Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v=u := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  have hK := actualOriginalProjection_kernel_nativeOrbit Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z
  constructor
  · intro hu
    have hm : u∈(mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z).toLinearMap.ker := hu
    rw [hK] at hm
    obtain ⟨X,hX⟩ := hm
    refine ⟨(e0).symm X,?_⟩
    rw [←actualOriginalNativeFundamental_all Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z X]
    exact hX
  · rintro ⟨v,rfl⟩
    have hm : actualOriginalNativeFundamental Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z v∈
        (mfderiv 𝓘(ℝ,HN) 𝓘(ℝ,HZ) (fun g : N0↦(psi).action g z) 1).toLinearMap.range := by
      refine ⟨e0 v,?_⟩
      exact actualOriginalNativeFundamental_calibrated Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z v
    rw [←hK] at hm
    exact hm

/-- Actual kernel(dpi) is EXACTLY the radical of the ORIGINAL ambient
omega0 restricted via the TRUE native inclusion derivative. This is
the real nondegeneracy-mod-vertical bridge for later form descent. -/
theorem actualOriginalProjection_kernel_characteristic_iff (z : Z)
    (u : letI := (B0).chartedSpace;TangentSpace 𝓘(ℝ,HZ) z) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z u=0 ↔
      ∀w : TangentSpace 𝓘(ℝ,HZ) z,
        actualComplexStandardOmega S.indices
          (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) (Subtype.val : Z→S.indices→ℂ) z u)
          (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,S.indices→ℂ) (Subtype.val : Z→S.indices→ℂ) z w)=0 := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  exact (actualOriginalProjection_kernel_realOrbit_iff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z u).trans
    (actualOriginalNativeCharacteristic_iff Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z u).symm

end CannasHarness.Chapter29OriginalQuotientCharacteristic
