import CannasHarness.Chapter22ActualHW17CoadjointOrbitPointwiseKks
import CannasHarness.Chapter22ActualHW17CoadjointFundamentalOperator

/-! Actual fundamental vector fields in the actual native orbit charts.
The derivative of the dual-valued chart immersion intertwines the
explicit linear coadjoint fields, whose local values span. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology CannasHarness.Smooth.Ch22HW17.NativeGroup
open Set Function ChartedSpace IsManifold
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]

local notation "D" => (E →L[ℝ] ℝ)
local notation "Q[" η "]" => NativeCoadjointOrbit (G := G) I η
local notation "R[" η "]" => OrbitHorzAt I η (1 : G)
local notation "J[" η "]" => 𝓘(ℝ,R[η])
local notation "JD" => 𝓘(ℝ,D)
local notation "𝔤" => GroupLieAlgebra I G

def nativeOrbitChartValueProjector (ξ : D) (g : G) : D →L[ℝ] R[ξ] :=
  (actualBaseOrbitSection (G := G) I ξ).horiz.comp (actualCoadjointOperator I g⁻¹)

def nativeOrbitChartValue (ξ : D) (g : G) : R[ξ] → D :=
  nativeOrbitValue (G := G) I ξ ∘ (nativeTranslatedOrbitChart I ξ g).symm

def nativeOrbitChartGenerator (ξ : D) (g : G) (r : R[ξ]) : E →L[ℝ] R[ξ] :=
  (nativeOrbitChartValueProjector I ξ g).comp
    (actualCoadjointInfinitesimalFamily (G := G) I (nativeOrbitChartValue I ξ g r))

def nativeOrbitChartTangentPullback (ξ : D) (g : G) (r : R[ξ]) : R[ξ] →L[ℝ] R[ξ] :=
  mfderiv J[ξ] J[ξ] (nativeTranslatedOrbitChart I ξ g).symm r

private theorem orbitChart_inAtlas (ξ : D) (g : G) :
    nativeTranslatedOrbitChart I ξ g ∈ maximalAtlas J[ξ] ∞ Q[ξ] :=
  subset_maximalAtlas ⟨g,rfl⟩

private theorem orbitChart_diff (ξ : D) (g : G) :
    (nativeTranslatedOrbitChart I ξ g).MDifferentiable J[ξ] J[ξ] :=
  mdifferentiable_of_mem_atlas ⟨g,rfl⟩

theorem nativeOrbitChartValue_smoothAt (ξ : D) (g : G) {r : R[ξ]}
    (hr : r ∈ (nativeTranslatedOrbitChart I ξ g).target) :
    ContDiffAt ℝ ∞ (nativeOrbitChartValue I ξ g) r :=
  ((actualNativeOrbitValue_smooth I ξ).contMDiffAt.comp r
    (contMDiffAt_symm_of_mem_maximalAtlas (orbitChart_inAtlas I ξ g) hr)).contDiffAt

theorem nativeOrbitChartGenerator_smoothAt (ξ : D) (g : G) {r : R[ξ]}
    (hr : r ∈ (nativeTranslatedOrbitChart I ξ g).target) :
    ContDiffAt ℝ ∞ (nativeOrbitChartGenerator I ξ g) r := by
  let A : D →L[ℝ] (E →L[ℝ] D) := actualCoadjointInfinitesimalFamily (G := G) I
  let L : D →L[ℝ] R[ξ] := nativeOrbitChartValueProjector I ξ g
  have hA : ContDiff ℝ ∞ (fun η : D => A η) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := D) (F := E →L[ℝ] D) A
  have h : ContDiffAt ℝ ∞ (fun t : R[ξ] => A (nativeOrbitChartValue I ξ g t)) r :=
    hA.contDiffAt.comp r (nativeOrbitChartValue_smoothAt I ξ g hr)
  have hc : ContDiffAt ℝ ∞ (fun _ : R[ξ] => L) r := contDiffAt_const
  exact hc.clm_comp h

/-- Exact derivatives of the fixed quotient chart and the original
dual-valued immersion, at each point reached by its actual local section. -/
theorem nativeOrbitChartGenerator_geometry (ξ : D) (g : G) {r : R[ξ]}
    (hr : r ∈ (nativeTranslatedOrbitChart I ξ g).target) :
    let P := actualBaseOrbitSection (G := G) I ξ
    let z := g * P.sectionFun r
    let T := actualNativeOrbitRightGenerator I ξ z
    let W := nativeOrbitChartGenerator I ξ g r
    (nativeOrbitChartTangentPullback I ξ g r).comp W = T ∧
      Function.Surjective W ∧
      (fderiv ℝ (nativeOrbitChartValue I ξ g) r).comp W =
        actualCoadjointInfinitesimalFamily (G := G) I (nativeOrbitChartValue I ξ g r) := by
  let P := actualBaseOrbitSection (G := G) I ξ
  let z := g * P.sectionFun r
  let e := nativeTranslatedOrbitChart I ξ g
  let q := e.symm r
  let v := nativeOrbitValue (G := G) I ξ
  let η := nativeOrbitChartValue I ξ g r
  let L := nativeOrbitChartValueProjector I ξ g
  let T := actualNativeOrbitRightGenerator I ξ z
  let W := nativeOrbitChartGenerator I ξ g r
  let de : R[ξ] →L[ℝ] R[ξ] := mfderiv J[ξ] J[ξ] e q
  let U := nativeOrbitChartTangentPullback I ξ g r
  let dV := actualNativeOrbitValueDerivative I ξ q
  have hq : q ∈ e.source := e.map_target hr
  have he : MDifferentiableAt J[ξ] J[ξ] e q :=
    ((orbitChart_diff I ξ g).mdifferentiableAt hq)
  have hS : MDifferentiableAt J[ξ] J[ξ] e.symm r :=
    ((orbitChart_diff I ξ g).symm.mdifferentiableAt hr)
  have hv : MDifferentiableAt J[ξ] JD v q :=
    (actualNativeOrbitValue_smooth I ξ).contMDiffAt.mdifferentiableAt (by simp)
  have hL : MDifferentiableAt JD J[ξ] L (v q) :=
    L.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  have hLC : mfderiv JD J[ξ] L (v q) = L := by
    rw [mfderiv_eq_fderiv]
    exact L.hasFDerivAt.fderiv
  have hde : de = L.comp dV := by
    have h := mfderiv_comp q hL hv
    rw [hLC] at h
    exact h
  have hdeU : de.comp U = ContinuousLinearMap.id ℝ R[ξ] := by
    have h := mfderiv_comp r he hS
    have heq : (e ∘ (e.symm : R[ξ] → Q[ξ])) =ᶠ[𝓝 r] id := by
      filter_upwards [e.open_target.mem_nhds hr] with t ht
      exact e.right_inv ht
    rw [heq.mfderiv_eq,mfderiv_id] at h
    exact h.symm
  have hη : η = actualCoadjoint I z ξ :=
    nativeOrbitValue_projection I ξ z
  have hC : actualCoadjointInfinitesimalFamily (G := G) I η = dV.comp T := by
    rw [actualCoadjointInfinitesimalFamily_eq,hη]
    exact actualNativeOrbitPointDerivative_transport I ξ z
  have hW : W = de.comp T := by
    change L.comp (actualCoadjointInfinitesimalFamily (G := G) I η) = _
    rw [hC,hde,ContinuousLinearMap.comp_assoc]
  have hinj : Function.Injective de := (orbitChart_diff I ξ g).mfderiv_injective hq
  have hUT : U.comp W = T := by
    apply ContinuousLinearMap.ext
    intro X
    apply hinj
    have h := congrArg (fun C : R[ξ] →L[ℝ] R[ξ] => C (W X)) hdeU
    exact h.trans (congrArg (fun C : E →L[ℝ] R[ξ] => C X) hW)
  have hWsur : Function.Surjective W := by
    rw [hW]
    exact ((orbitChart_diff I ξ g).mfderiv_surjective hq).comp
      (actualNativeOrbitRightGenerator_surjective I ξ z)
  have hV : fderiv ℝ (nativeOrbitChartValue I ξ g) r = dV.comp U := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp r hv hS
  refine ⟨hUT,hWsur,?_⟩
  rw [hV,ContinuousLinearMap.comp_assoc,hUT,← hC]

/-- Literal coordinate pullback of the named intrinsic KKS tensor,
before bundling it into a continuous alternating map. -/
def nativeOrbitChartKksBilin (ξ : D) (g : G) (r : R[ξ]) : R[ξ] →ₗ[ℝ] R[ξ] →ₗ[ℝ] ℝ :=
  let q := (nativeTranslatedOrbitChart I ξ g).symm r
  let U := (nativeOrbitChartTangentPullback I ξ g r).toLinearMap
  ((actualNativeOrbitPointKksForm I ξ q).compl₂ U).comp U

theorem nativeOrbitChartKksBilin_generator (ξ : D) (g : G) {r : R[ξ]}
    (hr : r ∈ (nativeTranslatedOrbitChart I ξ g).target) (X Y : 𝔤) :
    nativeOrbitChartKksBilin I ξ g r (nativeOrbitChartGenerator I ξ g r X)
        (nativeOrbitChartGenerator I ξ g r Y) =
      nativeOrbitChartValue I ξ g r (show E from (⁅X,Y⁆ : 𝔤)) := by
  let z := g * (actualBaseOrbitSection (G := G) I ξ).sectionFun r
  let p := nativeOrbitProjection (G := G) I ξ
  let U := nativeOrbitChartTangentPullback I ξ g r
  let W := nativeOrbitChartGenerator I ξ g r
  let T := actualNativeOrbitRightGenerator I ξ z
  have h : U.comp W = T := (nativeOrbitChartGenerator_geometry I ξ g hr).1
  change actualNativeOrbitPointKksForm I ξ (p z) (U (W X)) (U (W Y)) = _
  have hX : U (W X) = T X := congrArg (fun C : E →L[ℝ] R[ξ] => C X) h
  have hY : U (W Y) = T Y := congrArg (fun C : E →L[ℝ] R[ξ] => C Y) h
  rw [hX,hY,actualNativeOrbitPointKksForm_generator]
  exact congrArg (fun η : D => η (show E from (⁅X,Y⁆ : 𝔤)))
    (nativeOrbitValue_projection I ξ z).symm

#print axioms nativeOrbitChartGenerator_smoothAt
#print axioms nativeOrbitChartGenerator_geometry
#print axioms nativeOrbitChartKksBilin_generator
end CannasHarness.Smooth.Ch22HW17.NativeGroup
