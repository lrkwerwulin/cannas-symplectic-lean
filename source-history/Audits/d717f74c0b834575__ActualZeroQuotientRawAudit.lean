import CannasHarness.Chapter29OriginalZeroOrbitQuotient
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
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
open CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalKernelJointLevelAction
open CannasHarness.Chapter29OriginalKernelCompactFreeAction
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
namespace CannasHarness.ActualQuotientRaw.Original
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
example : CompactSpace N0 := actualOriginalKernelCompactSpace Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
example (g : N0) (z : Z) : letI := CSN
    letI := (B0).chartedSpace
    ((psi).action g z).val=g.val•z.val := rfl
example (z : Z) : letI := CSN
    letI := (B0).chartedSpace
    (psi).action 1 z=z := by
  letI := CSN
  letI := (B0).chartedSpace
  exact (psi).one z
example (g h : N0) (z : Z) : letI := CSN
    letI := (B0).chartedSpace
    (psi).action (g*h) z=(psi).action g ((psi).action h z) := by
  letI := CSN
  letI := (B0).chartedSpace
  exact (psi).mul g h z
example : letI := CSN
    letI := (B0).chartedSpace
    ContMDiff (𝓘(ℝ,HN).prod 𝓘(ℝ,HZ)) 𝓘(ℝ,HZ) ∞ (fun p : N0×Z↦(psi).action p.1 p.2) := by
  letI := CSN
  letI := (B0).chartedSpace
  exact (psi).smooth
example : letI := CSN
    letI := (B0).chartedSpace
    (psi).IsFree := hfree
example : letI := CSN
    letI := (B0).chartedSpace
    letI := (B0).isManifold
    (psi).toMulAction=actualOriginalKernelZeroMulAction Gamma normal bounds Z0 S.indices := rfl
example : letI := actualOriginalKernelZeroMulAction Gamma normal bounds Z0 S.indices
    actualOriginalZeroOrbitRel Gamma normal bounds Z0 P S=MulAction.orbitRel N0 Z := rfl
example : Function.Surjective pi0 := actualOriginalZeroQuotientProjection_surjective Gamma normal bounds Z0 P S
example : CompactSpace Z := actualOriginalZeroLevelCompactSpace Gamma normal bounds P S hCompact
example : CompactSpace Q0 := actualOriginalZeroQuotientCompactSpace Gamma normal bounds Z0 P S hCompact
example : letI := CSN
    letI := (B0).chartedSpace
    Nonempty (ChartedSpace HQ Q0) := ⟨CSQ⟩
example : letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    IsManifold 𝓘(ℝ,HQ) ∞ Q0 :=
  actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ContMDiff 𝓘(ℝ,HZ) 𝓘(ℝ,HQ) ∞ pi0 :=
  actualOriginalZeroQuotientProjection_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    IsPrincipalBundle (F := HQ) psi pi0 :=
  actualOriginalZeroQuotient_isPrincipalBundle Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example (z : Z) : pi0 ⁻¹' {pi0 z}=Set.range (fun g : N0↦actualKernelZeroRotation Gamma normal bounds S.indices g.val z) :=
  actualOriginalZeroQuotient_fibers Gamma normal bounds Z0 P S z
example : letI := CSN
    letI := (B0).chartedSpace
    T2Space Q0 := actualOriginalZeroQuotient_T2 Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example : letI := CSN
    letI := (B0).chartedSpace
    SecondCountableTopology Q0 :=
  actualOriginalZeroQuotient_secondCountable Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
example (b : Q0) : letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    ∃U : Set Q0,IsOpen U∧b∈U∧∃e : OpenPartialHomeomorph Z (Q0×N0),
      e.source=pi0 ⁻¹' U∧e.target=U×ˢ(univ : Set N0)∧
      ContMDiffOn 𝓘(ℝ,HZ) (𝓘(ℝ,HQ).prod 𝓘(ℝ,HN)) ∞ e e.source∧
      ContMDiffOn (𝓘(ℝ,HQ).prod 𝓘(ℝ,HN)) 𝓘(ℝ,HZ) ∞ e.symm e.target∧
      (∀z∈e.source,(e z).1=pi0 z)∧
      ∀z∈e.source,∀g : N0,(e ((psi).action g z)).2=g*(e z).2 := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  exact (actualOriginalZeroQuotient_isPrincipalBundle Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts).locally_trivial b
example (g : N0) (z : Z) : pi0 (actualKernelZeroRotation Gamma normal bounds S.indices g.val z)=pi0 z := by
  apply Quotient.sound
  exact ⟨g,rfl⟩
example (z0 : Z) :
    let q0 := actualOriginalLevelMomentBase Gamma normal bounds P S z0
    let hq0 := actualOriginalLevelMomentBase_mem Gamma normal bounds P S z0
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-
      Module.finrank ℝ (CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q0 hq0 hPrim hCharts))))) Q0) :=
  ⟨actualOriginalZeroQuotientChartedSpace_from_level Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z0⟩
example (z0 : Z) :
    let q0 := actualOriginalLevelMomentBase Gamma normal bounds P S z0
    let hq0 := actualOriginalLevelMomentBase_mem Gamma normal bounds P S z0
    letI := actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q0 hq0 hPrim hCharts
    letI := (B0).chartedSpace
    letI := actualOriginalZeroQuotientChartedSpace_from_level Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts z0
    IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-
      Module.finrank ℝ (CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q0 hq0 hPrim hCharts))))) ∞ Q0 :=
  actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact
    (actualOriginalLevelMomentBase Gamma normal bounds P S z0)
    (actualOriginalLevelMomentBase_mem Gamma normal bounds P S z0) hPrim hCharts
example : (inferInstance : TopologicalSpace Q0)=TopologicalSpace.coinduced pi0 (inferInstance : TopologicalSpace Z) := rfl
end CannasHarness.ActualQuotientRaw.Original

#print axioms CannasHarness.Chapter29OriginalKernelCompactFreeAction.OriginalNativeKernel
#print axioms CannasHarness.Chapter29OriginalKernelCompactFreeAction.actualOriginalKernelCompactSpace
#print axioms CannasHarness.Chapter29OriginalKernelCompactFreeAction.actualOriginalKernelZeroSmoothAction
#print axioms CannasHarness.Chapter29OriginalKernelCompactFreeAction.actualOriginalKernelZeroSmoothAction_toMulAction
#print axioms CannasHarness.Chapter29OriginalKernelCompactFreeAction.actualOriginalKernelZeroSmoothAction_free
#print axioms CannasHarness.Chapter29OriginalZeroOrbitQuotient.actualOriginalZeroOrbitRel
#print axioms CannasHarness.Chapter29OriginalZeroOrbitQuotient.ActualOriginalZeroOrbitQuotient
#print axioms CannasHarness.Chapter29OriginalZeroOrbitQuotient.actualOriginalZeroQuotientProjection
#print axioms CannasHarness.Chapter29OriginalZeroOrbitQuotient.actualOriginalZeroQuotientProjection_surjective
#print axioms CannasHarness.Chapter29OriginalZeroOrbitQuotient.actualOriginalZeroLevelCompactSpace
#print axioms CannasHarness.Chapter29OriginalZeroOrbitQuotient.actualOriginalZeroQuotientCompactSpace
#print axioms CannasHarness.Chapter29OriginalZeroOrbitQuotient.actualOriginalZeroQuotientChartedSpace
#print axioms CannasHarness.Chapter29OriginalZeroOrbitQuotient.actualOriginalZeroQuotientIsManifold
#print axioms CannasHarness.Chapter29OriginalZeroOrbitQuotient.actualOriginalZeroQuotientProjection_contMDiff
#print axioms CannasHarness.Chapter29OriginalZeroOrbitQuotient.actualOriginalZeroQuotient_isPrincipalBundle
#print axioms CannasHarness.Chapter29OriginalZeroOrbitQuotient.actualOriginalZeroQuotient_T2
#print axioms CannasHarness.Chapter29OriginalZeroOrbitQuotient.actualOriginalZeroQuotient_secondCountable
#print axioms CannasHarness.Chapter29OriginalZeroOrbitQuotient.actualOriginalZeroQuotient_fibers
#print axioms CannasHarness.Chapter29OriginalZeroOrbitQuotient.actualOriginalZeroQuotientChartedSpace_from_level
