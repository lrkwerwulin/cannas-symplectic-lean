import CannasHarness.Chapter28OriginalMomentFiniteOrbits
import CannasHarness.Chapter28CompactHeightInjectivity
import Mathlib.Topology.Algebra.ProperAction.Basic

/-! The ACTUAL original Circle orbit quotient with its inherited quotient
topology. Its relation is the native action orbit relation, not a moment
kernel relation. Compactness, preconnectedness and Hausdorffness are
proved for that very quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28OriginalCircleOrbitQuotient
open CannasHarness.Smooth
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter28HeightIntervalReachability
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- Native orbit relation from the ACTUAL original action. -/
def actualCircleOrbitSetoid (ψ : SmoothAction CircleModel Circle ℂ M) : Setoid M := by
  letI : MulAction Circle M := ψ.toMulAction
  exact MulAction.orbitRel Circle M

abbrev ActualCircleOrbitSpace (ψ : SmoothAction CircleModel Circle ℂ M) :=
  Quotient (actualCircleOrbitSetoid ψ)

def actualCircleOrbitProjection (ψ : SmoothAction CircleModel Circle ℂ M) : M → ActualCircleOrbitSpace ψ :=
  Quotient.mk (actualCircleOrbitSetoid ψ)

theorem actualCircleOrbitProjection_surjective (ψ : SmoothAction CircleModel Circle ℂ M) :
    Function.Surjective (actualCircleOrbitProjection ψ) := Quotient.mk_surjective

theorem continuous_actualCircleOrbitProjection (ψ : SmoothAction CircleModel Circle ℂ M) :
    Continuous (actualCircleOrbitProjection ψ) := continuous_quotient_mk'

/-- Exact quotient equality in terms of the actual full original orbit. -/
theorem actualCircleOrbitProjection_eq_iff (ψ : SmoothAction CircleModel Circle ℂ M) (p q : M) :
    actualCircleOrbitProjection ψ p = actualCircleOrbitProjection ψ q ↔ ∃ u : Circle, ψ.action u p = q := by
  constructor
  · intro he
    have hr := Quotient.exact he
    change ∃ u : Circle, ψ.action u q = p at hr
    obtain ⟨u,hu⟩ := hr
    refine ⟨u⁻¹,?_⟩
    rw [← hu,← ψ.mul,inv_mul_cancel,ψ.one]
  · rintro ⟨u,hu⟩
    apply Quotient.sound
    change ∃ v : Circle, ψ.action v q = p
    refine ⟨u⁻¹,?_⟩
    rw [← hu,← ψ.mul,inv_mul_cancel,ψ.one]

/-- Actual orbit projection is open in the inherited quotient topology. -/
theorem isOpenMap_actualCircleOrbitProjection (ψ : SmoothAction CircleModel Circle ℂ M) :
    IsOpenMap (actualCircleOrbitProjection ψ) := by
  letI : MulAction Circle M := ψ.toMulAction
  letI : ContinuousSMul Circle M := ⟨ψ.smooth.continuous⟩
  change IsOpenMap (Quotient.mk (MulAction.orbitRel Circle M))
  exact isOpenMap_quotient_mk'_mul

instance actualCircleOrbitSpace_compact [CompactSpace M]
    (ψ : SmoothAction CircleModel Circle ℂ M) : CompactSpace (ActualCircleOrbitSpace ψ) :=
  Quotient.compactSpace

instance actualCircleOrbitSpace_preconnected [PreconnectedSpace M]
    (ψ : SmoothAction CircleModel Circle ℂ M) : PreconnectedSpace (ActualCircleOrbitSpace ψ) :=
  preconnectedSpace_iff_univ.mpr (by
    rw [← Set.image_univ_of_surjective (actualCircleOrbitProjection_surjective ψ)]
    exact isPreconnected_univ.image (actualCircleOrbitProjection ψ)
      (continuous_actualCircleOrbitProjection ψ).continuousOn)

/-- Compactness of the actual original surface and the actual Circle
makes the true action proper; the native orbit quotient is Hausdorff. -/
instance actualCircleOrbitSpace_t2 [CompactSpace M] [T2Space M]
    (ψ : SmoothAction CircleModel Circle ℂ M) : T2Space (ActualCircleOrbitSpace ψ) := by
  letI : MulAction Circle M := ψ.toMulAction
  letI : ContinuousSMul Circle M := ⟨ψ.smooth.continuous⟩
  letI : ProperSMul Circle M := ⟨(ψ.smooth.continuous.prodMk continuous_snd).isProperMap⟩
  change T2Space (Quotient (MulAction.orbitRel Circle M))
  infer_instance

/-- Descend an actual invariant original height to the actual orbit
quotient. No equality of height fibers and orbits is built into the type. -/
def actualOrbitHeight (ψ : SmoothAction CircleModel Circle ℂ M) (H : M → ℝ)
    (hInv : ∀ (u : Circle) (p : M), H (ψ.action u p) = H p) : ActualCircleOrbitSpace ψ → ℝ :=
  Quotient.lift H (by
    intro p q hr
    change ∃ u : Circle, ψ.action u q = p at hr
    obtain ⟨u,hu⟩ := hr
    exact (congrArg H hu).symm.trans (hInv u q))

@[simp] theorem actualOrbitHeight_projection (ψ : SmoothAction CircleModel Circle ℂ M)
    (H : M → ℝ) (hInv : ∀ (u : Circle) (p : M), H (ψ.action u p) = H p) (p : M) :
    actualOrbitHeight ψ H hInv (actualCircleOrbitProjection ψ p) = H p := rfl

theorem continuous_actualOrbitHeight (ψ : SmoothAction CircleModel Circle ℂ M)
    (H : M → ℝ) (hInv : ∀ (u : Circle) (p : M), H (ψ.action u p) = H p)
    (hH : Continuous H) : Continuous (actualOrbitHeight ψ H hInv) := hH.quotient_lift _

/-- Local original-manifold height-section data, constructed later from
actual regular products or original singular charts, never a global
orbit/fiber hypothesis. -/
structure OriginalHeightSectionAt (ψ : SmoothAction CircleModel Circle ℂ M) (H : M → ℝ) (p : M) where
  W : Set M
  open_W : IsOpen W
  center : p ∈ W
  J : Set ℝ
  interval : J.OrdConnected
  sectionMap : ℝ → M
  continuous_section : ContinuousOn sectionMap J
  section_mem : ∀ t ∈ J, sectionMap t ∈ W
  height_mem : ∀ q ∈ W, H q ∈ J
  right_inverse : ∀ t ∈ J, H (sectionMap t) = t
  orbit_left_inverse : ∀ q ∈ W, ∃ u : Circle, ψ.action u (sectionMap (H q)) = q

/-- Actual original local moment section data becomes local interval
inverse-height data on the unchanged orbit quotient. Orbit equality is
needed only INSIDE the constructed original neighborhood. -/
theorem orbitHeightChart_of_original_section
    (ψ : SmoothAction CircleModel Circle ℂ M) (H : M → ℝ)
    (hInv : ∀ (u : Circle) (p : M), H (ψ.action u p) = H p)
    (p : M) (W : Set M) (hW : IsOpen W) (hp : p ∈ W) (J : Set ℝ) (hJ : J.OrdConnected)
    (σ : ℝ → M) (hσ : ContinuousOn σ J)
    (hMem : ∀ q ∈ W, H q ∈ J) (hRight : ∀ t ∈ J, H (σ t) = t)
    (hOrbit : ∀ q ∈ W, ∃ u : Circle, ψ.action u (σ (H q)) = q) :
    Nonempty (HeightChartAt (actualOrbitHeight ψ H hInv) (actualCircleOrbitProjection ψ p)) := by
  let π := actualCircleOrbitProjection ψ
  refine ⟨⟨π '' W,isOpenMap_actualCircleOrbitProjection ψ W hW,⟨p,hp,rfl⟩,J,hJ,
    π ∘ σ,(continuous_actualCircleOrbitProjection ψ).comp_continuousOn hσ,?_,?_,?_⟩⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact hMem q hq
  · intro t ht
    exact hRight t ht
  · rintro _ ⟨q,hq,rfl⟩
    exact (actualCircleOrbitProjection_eq_iff ψ (σ (H q)) q).mpr (hOrbit q hq)

/-- Literal local original height section produces the actual quotient
height chart used by the verified abstract globalization theorem. -/
theorem originalHeightSection_orbitHeightChart
    (ψ : SmoothAction CircleModel Circle ℂ M) (H : M → ℝ)
    (hInv : ∀ (u : Circle) (p : M), H (ψ.action u p) = H p)
    (p : M) (C : OriginalHeightSectionAt ψ H p) :
    Nonempty (HeightChartAt (actualOrbitHeight ψ H hInv) (actualCircleOrbitProjection ψ p)) :=
  orbitHeightChart_of_original_section ψ H hInv p C.W C.open_W C.center C.J C.interval
    C.sectionMap C.continuous_section C.height_mem C.right_inverse C.orbit_left_inverse

end CannasHarness.Chapter28OriginalCircleOrbitQuotient
