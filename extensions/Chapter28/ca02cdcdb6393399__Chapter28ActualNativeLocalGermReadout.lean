import CannasHarness.Chapter28ActualPhysicalRadialCechNormalization
import CannasHarness.Chapter28ActualNativePhysicalCechReadout

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Topology Manifold
namespace CannasHarness.Chapter28ActualNativeLocalGermReadout
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualNativePhysicalCechReadout
open CannasHarness.Chapter28ActualPhysicalCechTripleIntegralDefect
open CannasHarness.Chapter28ActualPhysicalRadialCechNormalization
open CannasHarness.Chapter28ActualPhysicalGaugeAnchorLift
open CannasHarness.Chapter28ActualPhysicalPotentialPeriodCalibration
open CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph

variable {ι N E F M P : Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ,F) ∞ P]
local notation "D" => CircleProductModel N
local notation "G" => (N → Circle)
local notation "V" => (D →L[ℝ] ℝ)
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

variable (φ : SmoothAction (CircleProductModel N) (N → Circle) F P) (ζ : SymplecticForm F P)
  (ν : P → (CircleProductModel N →L[ℝ] ℝ))
  {a : (N → Circle) → M → M} {μ : M → (CircleProductModel N →L[ℝ] ℝ)} {Ω : Form E M 2}
  (S : ActualNativeComparisonAtlas ι a φ.action μ ν Ω ζ.form)

/-- Just one true physical germ of the SAME native parent
transition. Its anchor phase need not be one. The reading is
on the whole actual preimage of this small window, not just a
choice of points in the regular stratum. -/
structure ActualNativePhysicalPotentialGerm (i j : ι) (q : V) where
  window : Set V
  window_open : IsOpen window
  anchor : q ∈ window
  parent : window ⊆ S.windows i ∩ S.windows j
  scalar : V → ℝ
  constant : G
  smooth : ContDiffOn ℝ ∞ scalar (range ν ∩ window)
  reads : EqOn (actualNativePhysicalGaugeMap φ ν (range ν ∩ window) scalar constant)
    (S.transition i j) (ν ⁻¹' window)

/-- No comparison of chosen germs across different points is
assumed. The native parent arrow is fixed and the only promises
are literal local readings wherever that parent pair is attained. -/
def ActualNativePhysicalCechGerms : Prop :=
  ∀ i j : ι, ∀ q ∈ actualPair (range ν) S.windows i j,
    Nonempty (ActualNativePhysicalPotentialGerm φ ζ ν S i j q)

theorem ActualNativePhysicalPotentialGerm.readoutOn
    {i j : ι} {q : V} (A : ActualNativePhysicalPotentialGerm φ ζ ν S i j q)
    (hP : Convex ℝ (range ν)) (hi : (interior (range ν)).Nonempty)
    {O : Set V} (hO : IsOpen O) (hSub : O ⊆ A.window) :
    let f := actualPhysicalGaugeAbsorbedScalar A.scalar q A.constant
    ContDiffOn ℝ ∞ f (range ν ∩ O) ∧
      EqOn (actualNativePhysicalGaugeMap φ ν (range ν ∩ O) f 1)
        (S.transition i j) (ν ⁻¹' O) := by
  let f := actualPhysicalGaugeAbsorbedScalar A.scalar q A.constant
  let Q := range ν ∩ A.window
  let Q' := range ν ∩ O
  have hc : Q' ⊆ Q := inter_subset_inter_right _ hSub
  have hS : ContDiffOn ℝ ∞ f Q :=
    actualPhysicalGaugeAbsorbedScalar_contDiffOn Q A.scalar q A.constant A.smooth
  have hu := (uniqueDiffOn_convex hP hi).inter A.window_open
  have hu' := (uniqueDiffOn_convex hP hi).inter hO
  refine ⟨hS.mono hc,?_⟩
  intro y hy
  have hQ' : ν y ∈ Q' := ⟨mem_range_self y,hy⟩
  have hv := hc hQ'
  have hcut := actualPhysicalPotentialPhase_withinRestrict_eq hc hu' f hS (1:G) hQ'
  have habs := actualPhysicalGaugeAbsorbedScalar_phase Q A.scalar q A.constant (ν y) (hu _ hv)
    (A.smooth.differentiableOn (by simp) _ hv)
  have he : actualPhysicalPotentialPhase Q' f 1 (ν y) =
      actualPhysicalPotentialPhase Q A.scalar A.constant (ν y) := by
    refine hcut.trans ?_
    simpa only [actualPhysicalPotentialPhase,one_mul] using habs
  exact (congrArg (fun g : G ↦ φ.action g y) he).trans (A.reads (hSub hy))

#print axioms ActualNativePhysicalPotentialGerm.readoutOn
end CannasHarness.Chapter28ActualNativeLocalGermReadout
