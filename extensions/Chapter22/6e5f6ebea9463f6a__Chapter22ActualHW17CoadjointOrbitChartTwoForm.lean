import CannasHarness.Chapter22ActualHW17CoadjointOrbitChartGenerators
import CannasHarness.Chapter22ActualHW17SmoothTwoFormFrame

/-! The native chart pullback of the intrinsic KKS tensor is a genuine
smooth continuous alternating differential form in every exact chart.
Smooth local right inverses of the actual spanning fields give its
coefficient smoothness, not an assumed orbit frame. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology CannasHarness.Smooth.Ch22HW17.NativeGroup
open Function Filter Set
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]

local notation "D" => (E →L[ℝ] ℝ)
local notation "R[" η "]" => OrbitHorzAt I η (1 : G)
local notation "Alt2[" η "]" => ((R[η]) [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Bilin[" η "]" => (R[η] →L[ℝ] R[η] →L[ℝ] ℝ)
local notation "𝔤" => GroupLieAlgebra I G

local instance nativeChartDual_finiteDimensional : FiniteDimensional ℝ D :=
  (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] D).finiteDimensional

def nativeOrbitChartKksBilinCLM (ξ : D) (g : G) (r : R[ξ]) : Bilin[ξ] :=
  let C : (R[ξ] →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (R[ξ] →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
  LinearMap.toContinuousLinearMap (C.toLinearMap.comp (nativeOrbitChartKksBilin I ξ g r))

theorem nativeOrbitChartKksBilinCLM_skew (ξ : D) (g : G) (r u v : R[ξ]) :
    nativeOrbitChartKksBilinCLM I ξ g r u v = -nativeOrbitChartKksBilinCLM I ξ g r v u := by
  let B := nativeOrbitChartKksBilinCLM I ξ g r
  have h (w : R[ξ]) : B w w = 0 := by
    let q := (nativeTranslatedOrbitChart I ξ g).symm r
    let U := nativeOrbitChartTangentPullback I ξ g r
    change actualNativeOrbitPointKksForm I ξ q (U w) (U w) = 0
    exact actualNativeOrbitPointKksForm_alternating I ξ q (U w)
  have hm := h (u+v)
  simp only [map_add,add_apply,h u,h v,zero_add,add_zero] at hm
  exact eq_neg_iff_add_eq_zero.mpr ((add_comm (B u v) (B v u)).trans hm)

def nativeOrbitChartKksTwoForm (ξ : D) (g : G) (r : R[ξ]) : Alt2[ξ] :=
  actualAltTwoFromBilinear (nativeOrbitChartKksBilinCLM I ξ g r)

theorem nativeOrbitChartKksTwoForm_literal (ξ : D) (g : G) (r u v : R[ξ]) :
    nativeOrbitChartKksTwoForm I ξ g r ![u,v] = nativeOrbitChartKksBilinCLM I ξ g r u v :=
  actualAltTwoFromBilinear_apply_skew _
    (nativeOrbitChartKksBilinCLM_skew I ξ g r) u v

theorem nativeOrbitChartKksTwoForm_generator (ξ : D) (g : G) {r : R[ξ]}
    (hr : r ∈ (nativeTranslatedOrbitChart I ξ g).target) (X Y : 𝔤) :
    nativeOrbitChartKksTwoForm I ξ g r
      ![nativeOrbitChartGenerator I ξ g r X,nativeOrbitChartGenerator I ξ g r Y] =
      nativeOrbitChartValue I ξ g r (show E from (⁅X,Y⁆ : 𝔤)) := by
  rw [nativeOrbitChartKksTwoForm_literal]
  exact nativeOrbitChartKksBilin_generator I ξ g hr X Y

theorem nativeOrbitChartKksTwoForm_smoothAt (ξ : D) (g : G) {r : R[ξ]}
    (hr : r ∈ (nativeTranslatedOrbitChart I ξ g).target) :
    ContDiffAt ℝ ∞ (nativeOrbitChartKksTwoForm I ξ g) r := by
  let W := nativeOrbitChartGenerator I ξ g
  let η := nativeOrbitChartValue I ξ g
  obtain ⟨S,hS,hRight⟩ := actualSmoothLocalRightInverse
    (nativeOrbitChartGenerator_smoothAt I ξ g hr) (nativeOrbitChartGenerator_geometry I ξ g hr).2.1
  let C : D →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) := actualKksPairingFamily (G := G) I
  let B : R[ξ] → Bilin[ξ] := fun t => actualPullbackRealBilin (C (η t)) (S t)
  have hC : ContDiff ℝ ∞ (fun z : D => C z) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := D) (F := E →L[ℝ] E →L[ℝ] ℝ) C
  have hc : ContDiffAt ℝ ∞ (fun t => C (η t)) r :=
    hC.contDiffAt.comp r (nativeOrbitChartValue_smoothAt I ξ g hr)
  have hEq : nativeOrbitChartKksBilinCLM I ξ g =ᶠ[𝓝 r] B := by
    filter_upwards [hRight,(nativeTranslatedOrbitChart I ξ g).open_target.mem_nhds hr] with t ht hT
    ext u : 1
    ext v : 1
    have hu : W t (S t u) = u := congrArg (fun L : R[ξ] →L[ℝ] R[ξ] => L u) ht
    have hv : W t (S t v) = v := congrArg (fun L : R[ξ] →L[ℝ] R[ξ] => L v) ht
    calc
      nativeOrbitChartKksBilin I ξ g t u v =
          nativeOrbitChartKksBilin I ξ g t (W t (S t u)) (W t (S t v)) := by rw [hu,hv]
      _ = C (η t) (S t u) (S t v) :=
        (nativeOrbitChartKksBilin_generator I ξ g hT (S t u) (S t v)).trans
          (actualKksPairingFamily_apply (G := G) I (η t) (S t u) (S t v)).symm
  have hSm := actualSmoothAltTwoPullback hc hS
  apply hSm.congr_of_eventuallyEq
  exact hEq.mono fun t ht =>
    congrArg (fun b : Bilin[ξ] => actualAltTwoFromBilinear b) ht

#print axioms nativeOrbitChartKksTwoForm_literal
#print axioms nativeOrbitChartKksTwoForm_generator
#print axioms nativeOrbitChartKksTwoForm_smoothAt
end CannasHarness.Smooth.Ch22HW17.NativeGroup
