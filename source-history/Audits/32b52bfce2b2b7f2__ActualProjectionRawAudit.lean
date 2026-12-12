import CannasHarness.Chapter29OriginalZeroNativeSubmersion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
open CannasHarness.Smooth
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalKernelJointLevelAction
open CannasHarness.Chapter29OriginalKernelCompactFreeAction
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29PrincipalNativeSections
open CannasHarness.Chapter29OriginalZeroNativeSubmersion
namespace CannasHarness.RawActualNativeProjection.Original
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


example (z : Z) : letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ∃U : Set Q0,IsOpen U∧pi0 z∈U∧∃s : Q0→Z,
      ContMDiffOn 𝓘(ℝ,HQ) 𝓘(ℝ,HZ) ∞ s U∧s (pi0 z)=z∧∀b∈U,pi0 (s b)=b :=
  actualOriginalZero_local_section_through Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z
example (b : Q0) : letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ∃U : Set Q0,IsOpen U∧b∈U∧∃s : Q0→Z,
      ContMDiffOn 𝓘(ℝ,HQ) 𝓘(ℝ,HZ) ∞ s U∧∀c∈U,pi0 (s c)=c :=
  actualOriginalZero_local_section_at Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts b
example (z : Z) : letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ∃L : TangentSpace 𝓘(ℝ,HQ) (pi0 z)→L[ℝ]TangentSpace 𝓘(ℝ,HZ) z,
      (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z).comp L=ContinuousLinearMap.id ℝ _ :=
  actualOriginalZero_projection_mfderiv_rightInverse Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z
example (z : Z) : letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    Function.Surjective (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z) :=
  actualOriginalZero_projection_mfderiv_surjective Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z
example (z : Z) : letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ∀v : TangentSpace 𝓘(ℝ,HQ) (pi0 z),∃w : TangentSpace 𝓘(ℝ,HZ) z,
      mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z w=v := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  exact actualOriginalZero_projection_mfderiv_surjective Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z
example (z : Z) : letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ∃U : Set Q0,IsOpen U∧pi0 z∈U∧∃s : Q0→Z,
      ContMDiffAt 𝓘(ℝ,HQ) 𝓘(ℝ,HZ) ∞ s (pi0 z)∧s (pi0 z)=z∧
      pi0∘s=ᶠ[𝓝 (pi0 z)] id := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  rcases actualOriginalZero_local_section_through Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z with ⟨U,hU,hz,s,hs,hsz,hsPi⟩
  refine ⟨U,hU,hz,s,hs.contMDiffAt (hU.mem_nhds hz),hsz,?_⟩
  filter_upwards [hU.mem_nhds hz] with b hb
  exact hsPi b hb
example (z : Z) : letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ∃L : TangentSpace 𝓘(ℝ,HQ) (pi0 z)→L[ℝ]TangentSpace 𝓘(ℝ,HZ) z,
      Function.RightInverse L (mfderiv 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) pi0 z) := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  rcases actualOriginalZero_projection_mfderiv_rightInverse Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts z with ⟨L,hL⟩
  refine ⟨L,fun v↦?_⟩
  exact congrArg (fun A : TangentSpace 𝓘(ℝ,HQ) (pi0 z)→L[ℝ]TangentSpace 𝓘(ℝ,HQ) (pi0 z)↦A v) hL
example (z0 : Z) :
    let q0 := actualOriginalLevelMomentBase Gamma normal bounds P S z0
    let hq0 := actualOriginalLevelMomentBase_mem Gamma normal bounds P S z0
    letI := actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q0 hq0 hPrim hCharts
    letI := (B0).chartedSpace
    letI := actualOriginalZeroQuotientChartedSpace_from_level Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z0
    Function.Surjective (mfderiv 𝓘(ℝ,HZ)
      𝓘(ℝ,EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-Module.finrank ℝ
        (CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q0 hq0 hPrim hCharts))))) pi0 z0) :=
  actualOriginalZero_projection_mfderiv_surjective Gamma normal bounds Z0 R0 h0 P S hCompact
    (actualOriginalLevelMomentBase Gamma normal bounds P S z0)
    (actualOriginalLevelMomentBase_mem Gamma normal bounds P S z0) hPrim hCharts z0
end CannasHarness.RawActualNativeProjection.Original

namespace CannasHarness.RawActualNativeProjection.Generic
variable {D G E M F B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B]
  {psi : SmoothAction D G E M} {pi0 : M→B}
example (hP : IsPrincipalBundle (F := F) psi pi0) (p : M) :
    ∃U : Set B,IsOpen U∧pi0 p∈U∧∃s : B→M,
      ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ s U∧s (pi0 p)=p∧∀b∈U,pi0 (s b)=b :=
  principal_local_section_through hP p
example (hP : IsPrincipalBundle (F := F) psi pi0) (p : M) :
    ∃L : TangentSpace 𝓘(ℝ,F) (pi0 p)→L[ℝ]TangentSpace 𝓘(ℝ,E) p,
      (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) pi0 p).comp L=ContinuousLinearMap.id ℝ _ :=
  principal_projection_mfderiv_rightInverse hP p
example (hP : IsPrincipalBundle (F := F) psi pi0) (p : M) :
    Function.Surjective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) pi0 p) :=
  principal_projection_mfderiv_surjective hP p
end CannasHarness.RawActualNativeProjection.Generic

#print axioms CannasHarness.Chapter29PrincipalNativeSections.principal_local_section_through
#print axioms CannasHarness.Chapter29PrincipalNativeSections.principal_projection_mfderiv_rightInverse
#print axioms CannasHarness.Chapter29PrincipalNativeSections.principal_projection_mfderiv_surjective
#print axioms CannasHarness.Chapter29OriginalZeroNativeSubmersion.actualOriginalZero_local_section_through
#print axioms CannasHarness.Chapter29OriginalZeroNativeSubmersion.actualOriginalZero_local_section_at
#print axioms CannasHarness.Chapter29OriginalZeroNativeSubmersion.actualOriginalZero_projection_mfderiv_rightInverse
#print axioms CannasHarness.Chapter29OriginalZeroNativeSubmersion.actualOriginalZero_projection_mfderiv_surjective
