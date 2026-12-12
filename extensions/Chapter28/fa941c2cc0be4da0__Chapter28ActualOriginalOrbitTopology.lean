import CannasHarness.Chapter28OriginalLocalMomentOrbitFibers
import Mathlib.Topology.Algebra.ProperAction.Basic

/-! Actual ORIGINAL-G orbit quotient with unchanged action relation and
quotient topology. No moment-kernel relation is built into its type. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalOrbitTopology
open CannasHarness.Smooth
variable {D E G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

def actualOriginalOrbitSetoid (psi : SmoothAction D G E M) : Setoid M := by
  letI : MulAction G M := psi.toMulAction
  exact MulAction.orbitRel G M

abbrev ActualOriginalOrbitSpace (psi : SmoothAction D G E M) := Quotient (actualOriginalOrbitSetoid psi)

def actualOriginalOrbitProjection (psi : SmoothAction D G E M) : M→ActualOriginalOrbitSpace psi :=
  Quotient.mk (actualOriginalOrbitSetoid psi)

theorem actualOriginalOrbitProjection_surjective (psi : SmoothAction D G E M) :
    Function.Surjective (actualOriginalOrbitProjection psi) := Quotient.mk_surjective

theorem actualOriginalOrbitProjection_continuous (psi : SmoothAction D G E M) :
    Continuous (actualOriginalOrbitProjection psi) := continuous_quotient_mk'

theorem actualOriginalOrbitProjection_eq_iff (psi : SmoothAction D G E M) (x y : M) :
    actualOriginalOrbitProjection psi x=actualOriginalOrbitProjection psi y ↔ ∃a : G,psi.action a x=y := by
  constructor
  · intro he
    have hr := Quotient.exact he
    change ∃a : G,psi.action a y=x at hr
    obtain ⟨a,ha⟩ := hr
    refine ⟨a⁻¹,?_⟩
    rw [← ha,← psi.mul,inv_mul_cancel,psi.one]
  · rintro ⟨a,ha⟩
    apply Quotient.sound
    change ∃b : G,psi.action b y=x
    refine ⟨a⁻¹,?_⟩
    rw [← ha,← psi.mul,inv_mul_cancel,psi.one]

theorem actualOriginalOrbitProjection_open (psi : SmoothAction D G E M) :
    IsOpenMap (actualOriginalOrbitProjection psi) := by
  letI : MulAction G M := psi.toMulAction
  letI : ContinuousSMul G M := ⟨psi.smooth.continuous⟩
  change IsOpenMap (Quotient.mk (MulAction.orbitRel G M))
  exact isOpenMap_quotient_mk'_mul

instance actualOriginalOrbitSpace_compact [CompactSpace M] (psi : SmoothAction D G E M) :
    CompactSpace (ActualOriginalOrbitSpace psi) := Quotient.compactSpace

instance actualOriginalOrbitSpace_preconnected [PreconnectedSpace M] (psi : SmoothAction D G E M) :
    PreconnectedSpace (ActualOriginalOrbitSpace psi) :=
  preconnectedSpace_iff_univ.mpr (by
    rw [← Set.image_univ_of_surjective (actualOriginalOrbitProjection_surjective psi)]
    exact isPreconnected_univ.image (actualOriginalOrbitProjection psi)
      (actualOriginalOrbitProjection_continuous psi).continuousOn)

instance actualOriginalOrbitSpace_t2 [CompactSpace G] [CompactSpace M] [T2Space M]
    (psi : SmoothAction D G E M) : T2Space (ActualOriginalOrbitSpace psi) := by
  letI : MulAction G M := psi.toMulAction
  letI : ContinuousSMul G M := ⟨psi.smooth.continuous⟩
  letI : ProperSMul G M := ⟨(psi.smooth.continuous.prodMk continuous_snd).isProperMap⟩
  change T2Space (Quotient (MulAction.orbitRel G M))
  infer_instance

def actualOriginalOrbitMoment (psi : SmoothAction D G E M) (mu : M→D→L[ℝ]ℝ)
    (hInv : ∀a : G,∀x : M,mu (psi.action a x)=mu x) : ActualOriginalOrbitSpace psi→D→L[ℝ]ℝ :=
  Quotient.lift mu (by
    intro x y hr
    change ∃a : G,psi.action a y=x at hr
    obtain ⟨a,ha⟩ := hr
    exact (congrArg mu ha).symm.trans (hInv a y))

theorem actualOriginalOrbitMoment_projection (psi : SmoothAction D G E M) (mu : M→D→L[ℝ]ℝ)
    (hInv : ∀a : G,∀x : M,mu (psi.action a x)=mu x) (x : M) :
    actualOriginalOrbitMoment psi mu hInv (actualOriginalOrbitProjection psi x)=mu x := rfl

theorem actualOriginalOrbitMoment_continuous (psi : SmoothAction D G E M) (mu : M→D→L[ℝ]ℝ)
    (hInv : ∀a : G,∀x : M,mu (psi.action a x)=mu x) (hMu : Continuous mu) :
    Continuous (actualOriginalOrbitMoment psi mu hInv) := hMu.quotient_lift _

end CannasHarness.Chapter28ActualOriginalOrbitTopology
