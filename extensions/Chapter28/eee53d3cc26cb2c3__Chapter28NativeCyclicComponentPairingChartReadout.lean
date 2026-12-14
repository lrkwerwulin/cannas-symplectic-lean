import CannasHarness.Chapter28NativeCyclicBilinearChartTransport
import CannasHarness.Chapter28NativeCyclicStratumComponentTangent

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeCyclicComponentPairingChartReadout

open CannasHarness.Chapter28NativeCyclicFixedPairing
open CannasHarness.Chapter28NativeCyclicBilinearChartTransport
open CannasHarness.Chapter28NativeCyclicStratumCharts
open CannasHarness.Chapter28NativeCyclicStratumComponentCharts
open CannasHarness.Chapter28NativeCyclicStratumComponentManifold
open CannasHarness.Chapter28NativeCyclicStratumComponentTangent

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable {S : Set M} {f : M → M}
local notation "K" => nativeCyclicStratumModel (E:=E) f
local notation "C" => connectedComponent
local notation "IE" => 𝓘(ℝ,E)
variable (A : (p : S) → ActualCyclicStratumChart (E:=E) S f p)

/-- On the whole true normalized component target, the original
point is read off by the actual ambient inverse at the FIXED linear
model change, not via a varying tangent identification. -/
theorem cyclicStratumComponent_chart_parameter (p : S) (q : C p) (x : K p)
    (hx : x ∈ (cyclicStratumComponentChart A p q).target) :
    let J := cyclicStratumComponentInclusionJet A p q
    J x ∈ (A q.1).ambient.target ∧
      cyclicStratumComponentInclusion p ((cyclicStratumComponentChart A p q).symm x) =
        (A q.1).ambient.symm (J x) := by
  let J := cyclicStratumComponentInclusionJet A p q
  let L := cyclicStratumComponentModelEquiv A p q
  obtain ⟨hT,hF⟩ := cyclicStratumComponentChart_inverse A p q x hx
  constructor
  · rw [(A q.1).target_eq] at hT
    exact hT
  · change (((cyclicStratumComponentChart A p q).symm x : S):M) =
      (A q.1).ambient.symm (J x)
    rw [hF]
    exact (A q.1).inverse_formula (L.symm x) hT

/-- Literal native pullback on the installed component, using its `mfderiv`. -/
def cyclicStratumComponentNativePairing (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) (p : S) (q : C p) :
    K p →L[ℝ] K p →L[ℝ] ℝ :=
  letI := cyclicStratumComponentChartedSpace A p
  cyclicBilinearPullback (Ω (cyclicStratumComponentInclusion p q))
    (show K p →L[ℝ] E from mfderiv 𝓘(ℝ,K p) IE (cyclicStratumComponentInclusion p) q)

/-- Exact coefficient identity at EVERY point in the true component
target. Both tangent slots use the same constant original fixed
model change as the base variable. -/
theorem cyclicStratumComponent_pairing_chart_readout
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) (p : S) (q : C p) (x : K p)
    (hx : x ∈ (cyclicStratumComponentChart A p q).target) :
    letI := cyclicStratumComponentChartedSpace A p
    let J := cyclicStratumComponentInclusionJet A p q
    cyclicNativeBilinearInChart (cyclicStratumComponentNativePairing A Ω p)
        (cyclicStratumComponentChart A p q) x =
      cyclicBilinearPullback (cyclicNativeBilinearInChart Ω (A q.1).ambient (J x)) J := by
  letI := cyclicStratumComponentChartedSpace A p
  letI := cyclicStratumComponent_isManifold A p
  let I := 𝓘(ℝ,K p)
  let J := cyclicStratumComponentInclusionJet A p q
  let c := cyclicStratumComponentChart A p q
  let a := (A q.1).ambient
  let i := cyclicStratumComponentInclusion p
  let g := i ∘ (c.symm : K p → C p)
  let D : E →L[ℝ] E := mfderiv IE IE a.symm (J x)
  let P : K p →L[ℝ] K p := mfderiv I I c.symm x
  let Q : K p →L[ℝ] E := mfderiv I IE i (c.symm x)
  have hI : ContMDiff I IE ∞ i := cyclicStratumComponent_inclusion_contMDiff A p
  have hCAt : ContMDiffAt I I ∞ c.symm x :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas (I:=I) q) hx
  have hC : HasMFDerivAt I I c.symm x P := (hCAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have hQ : HasMFDerivAt I IE i (c.symm x) Q :=
    (hI.mdifferentiableAt (by simp)).hasMFDerivAt
  have hLeft : HasMFDerivAt I IE g x (Q.comp P) := hQ.comp x hC
  have hJa : J x ∈ a.target := (cyclicStratumComponent_chart_parameter A p q x hx).1
  have hDAt : ContMDiffAt IE IE ∞ a.symm (J x) :=
    (A q.1).ambient_inverse_smooth.contMDiffAt (a.open_target.mem_nhds hJa)
  have hD : HasMFDerivAt IE IE a.symm (J x) D := (hDAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have hJ : HasMFDerivAt I IE J x J := J.hasFDerivAt.hasMFDerivAt
  have hEq : g =ᶠ[𝓝 x] a.symm ∘ J := by
    filter_upwards [c.open_target.mem_nhds hx] with y hy
    exact (cyclicStratumComponent_chart_parameter A p q y hy).2
  have hRight : HasMFDerivAt I IE g x (D.comp J) :=
    (hD.comp x hJ).congr_of_eventuallyEq hEq
  have hJet : Q.comp P = D.comp J := hLeft.mfderiv.symm.trans hRight.mfderiv
  have hpt : g x = a.symm (J x) := (cyclicStratumComponent_chart_parameter A p q x hx).2
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  exact congrArg₂ (fun y : M ↦ fun L : K p →L[ℝ] E ↦ Ω y (L u) (L v)) hpt hJet

variable [IsManifold (modelWithCornersSelf ℝ E) ∞ M]

/-- In the actual component chart the same pointwise native pullback
is a C∞ family of true bilinear coefficients. -/
theorem cyclicStratumComponent_pairing_chart_contDiffOn
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) (hΩ : CyclicNativeBilinearChartSmooth Ω)
    (p : S) (q : C p) :
    letI := cyclicStratumComponentChartedSpace A p
    ContDiffOn ℝ ∞
      (cyclicNativeBilinearInChart (cyclicStratumComponentNativePairing A Ω p)
        (cyclicStratumComponentChart A p q))
      (cyclicStratumComponentChart A p q).target := by
  letI := cyclicStratumComponentChartedSpace A p
  let a := (A q.1).ambient
  let J := cyclicStratumComponentInclusionJet A p q
  let V := (cyclicStratumComponentChart A p q).target
  have hM : MapsTo J V a.target :=
    fun x hx ↦ (cyclicStratumComponent_chart_parameter A p q x hx).1
  have h := (cyclicNativeBilinearInChart_contDiffOn Ω hΩ a (A q.1).ambient_inverse_smooth).comp
    J.contDiff.contDiffOn hM
  exact (cyclicBilinearPullback_contDiffOn h contDiffOn_const).congr
    (cyclicStratumComponent_pairing_chart_readout A Ω p q)

#print axioms cyclicStratumComponent_chart_parameter
#print axioms cyclicStratumComponent_pairing_chart_readout
#print axioms cyclicStratumComponent_pairing_chart_contDiffOn
end CannasHarness.Chapter28NativeCyclicComponentPairingChartReadout
