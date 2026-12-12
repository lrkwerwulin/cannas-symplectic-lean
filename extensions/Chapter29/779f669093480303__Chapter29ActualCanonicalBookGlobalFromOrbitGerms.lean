import CannasHarness.Chapter29ActualCanonicalBookGlobalFromLocal
import CannasHarness.Chapter28ActualFiniteNativeMomentComparisonCover
import CannasHarness.Chapter29OriginalResidualOrbitMoment
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module Topology TopologicalSpace Function
open scoped Manifold ContDiff BigOperators
namespace CannasHarness.Chapter29ActualCanonicalBookGlobalFromOrbitGerms
open CannasHarness.Smooth
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalZeroNativeSubmersion
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29OriginalResidualOrbitMoment
open CannasHarness.Chapter29ActualBookMarkedDualCoordinates
open CannasHarness.Chapter29BookFixedStockAction
open CannasHarness.Chapter29BookResidualNormalization
open CannasHarness.Chapter29ActualCanonicalBookGlueAction
open CannasHarness.Chapter29ActualBookMarkedInterior
open CannasHarness.Chapter29ActualCanonicalMixedFixedMarking
open CannasHarness.Chapter29ActualCanonicalBookGlobalFromLocal
open CannasHarness.Chapter28NativeSaturatedMomentComparison
open CannasHarness.Chapter28ActualFiniteNativeMomentComparisonCover
variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J:=Fin n) Gamma P p))
local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "HN" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts)
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "HQ" => EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-Module.finrank ℝ HN))
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "IMQ" => actualOriginalZeroQuotientIsManifold Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "muQ" => actualOriginalResidualMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "muP" => actualOriginalResidualMomentToCarrier Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "phaseQ" => actualOriginalResidualPhaseMap Gamma normal bounds Z0 P S hCompact q hq hPrim hCharts
local notation "Tdual" => actualBookMarkedDualCoordinates R0
local notation "νBook" => ((Tdual : (D→L[ℝ]ℝ)→(Fin m→ℝ)) ∘ muQ)
local notation "Iᴺ" => 𝓘(ℝ,HQ)
local notation "Vₛ" => (Fin m→ℝ)
local notation "Tₛ" => (Fin m→Circle)
local notation "Poly" => ((Tdual) '' P)
local notation "actFixed" => actualBookCanonicalFixedMulAction Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts
local notation "OmegaBook" => actualBookReducedSymplecticForm Gamma normal bounds Z0 R0 h0 P S
  hCompact q hq hPrim hCharts

include h0 in
/-- The SAME canonical marked quotient has preconnected whole fibers,
including singular boundary values. Use the genuine torus phase
of its actual square-root point, not mere interior freeness. -/
theorem actualCanonicalBookMarked_fiber_preconnected (v : Vₛ) (hv : v∈Poly) :
    IsPreconnected (νBook ⁻¹' ({v}:Set Vₛ)) := by
  obtain ⟨ξ,hξ,hv'⟩ := hv
  let a : P := ⟨ξ,hξ⟩
  let f : (Fin n→Circle)→Q0 := fun t↦phaseQ (a,t)
  have hF : Continuous f := (actualOriginalResidualPhaseMap_continuous Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts).comp (continuous_const.prodMk continuous_id)
  have he : νBook ⁻¹' ({v}:Set Vₛ)=range f := by
    ext y
    constructor
    · intro hy
      have hy' : νBook y=v := mem_singleton_iff.mp hy
      have hm : muP y=a := Subtype.ext ((Tdual).injective (hy'.trans hv'.symm))
      obtain ⟨t,ht⟩ := exists_actualOriginalResidualPhase_at_moment Gamma normal bounds Z0 R0 h0 P S
        hCompact q hq hPrim hCharts y
      refine ⟨t,?_⟩
      change phaseQ (a,t)=y
      rw [←hm]
      exact ht
    · rintro ⟨t,rfl⟩
      have h := actualOriginalResidualPhaseMap_moment Gamma normal bounds Z0 R0 h0 P S
        hCompact q hq hPrim hCharts (a,t)
      exact mem_singleton_iff.mpr ((congrArg (fun x : P↦(Tdual) x.val) h).trans hv')
  rw [he]
  exact isPreconnected_range hF

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M] [T2Space M]
  [MulAction (Fin m→Circle) M] [ContinuousSMul (Fin m→Circle) M]
local notation "Iᴹ" => 𝓘(ℝ,E)

/-- Only actual comparisons around each original orbit remain as
local inputs. Canonical target connectedness, common moment-open
shrinking, finite subcover, phase overlaps and symplectic gluing
are achieved. This is not yet construction of the local models. -/
theorem exists_actualCanonicalBookGlobalComparison_of_orbitGerms
    (Ω : SymplecticForm E M)
    (μ : M→Vₛ) (hμ : ContMDiff Iᴹ 𝓘(ℝ,Vₛ) ∞ μ) (hImg : range μ=Poly)
    (hInvM : ∀(a : Tₛ)(x : M),μ (a•x)=μ x)
    (hConnM : ∀v∈Poly,IsPreconnected (μ ⁻¹' ({v}:Set Vₛ)))
    (hLocal : letI := CSN
      letI := (B0).chartedSpace
      letI := CSQ
      letI := IMQ
      letI := actFixed
      ∀v∈Poly,Nonempty (ActualLocalMomentOrbitGerm (G:=Tₛ) μ νBook Ω.form (OmegaBook).form v)) :
    letI := CSN
    letI := (B0).chartedSpace
    letI := CSQ
    letI := IMQ
    letI := actFixed
    ∃ e : Diffeomorph Iᴹ Iᴺ M Q0 ∞,
      (∀x,νBook (e x)=μ x) ∧ (∀(a : Tₛ)(x : M),e (a•x)=a•e x) ∧ IsSymplectomorphism Ω OmegaBook e := by
  letI := CSN
  letI := (B0).chartedSpace
  letI := CSQ
  letI := IMQ
  letI := actFixed
  letI := actualOriginalZeroQuotientCompactSpace Gamma normal bounds Z0 P S hCompact
  letI := actualOriginalZeroQuotient_T2 Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  letI := standardCircleProductChartedSpace (Fin m)
  have hAct := actualBookGlueAction_contMDiff Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
  letI : ContinuousSMul Tₛ Q0 := ⟨hAct.continuous⟩
  have hν := actualCanonicalBookCoordinateMoment_smooth Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts
  have hCap : IsCompact Poly := hCompact.image (Tdual).continuous
  have hInvN (a : Tₛ) (y : Q0) : νBook (a•y)=νBook y :=
    congrArg (Tdual) (actualBookCanonicalFixed_moment_invariant Gamma normal bounds Z0 R0 h0
      P S hCompact q hq hPrim hCharts a y)
  let Ψ := OmegaBook
  obtain ⟨C⟩ := exists_actualFiniteNativeMomentComparisonCover_of_orbitGerms
    μ νBook Ω.form Ψ.form hμ.continuous hν.continuous Poly hCap hLocal hConnM
    (actualCanonicalBookMarked_fiber_preconnected Gamma normal bounds Z0 R0 h0 P S
      hCompact q hq hPrim hCharts) hInvM hInvN
  letI := C.finiteIndex
  exact exists_actualCanonicalBookGlobalComparison_of_local Gamma normal bounds Z0 R0 h0 P S
    hCompact q hq hPrim hCharts Ω μ hμ hImg hInvM C.windows C.open_windows C.covers
    (actualFiniteCoverComp μ νBook Ω.form Ψ.form hμ.continuous hν.continuous Poly C)
    (actualFiniteCoverComp_forward μ νBook Ω.form Ψ.form hμ.continuous hν.continuous Poly C)
    (actualFiniteCoverComp_backward μ νBook Ω.form Ψ.form hμ.continuous hν.continuous Poly C)
    (actualFiniteCoverComp_form μ νBook Ω.form Ψ.form hμ.continuous hν.continuous Poly C)
    (actualFiniteCoverComp_equivariance μ νBook Ω.form Ψ.form hμ.continuous hν.continuous Poly C)

end CannasHarness.Chapter29ActualCanonicalBookGlobalFromOrbitGerms
