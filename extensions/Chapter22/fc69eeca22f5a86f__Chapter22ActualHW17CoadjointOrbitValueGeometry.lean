import CannasHarness.Chapter22ActualHW17CoadjointOrbitAtlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! The genuine quotient projection and dual-valued orbit map are smooth
for the constructed native orbit atlas. The map into the actual dual has
injective tangent maps, and the quotient projection has surjective tangent
maps, from the true local sections. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function Filter ChartedSpace IsManifold
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]

local notation "D" => (E →L[ℝ] ℝ)
local notation "Q[" η "]" => NativeCoadjointOrbit (G := G) I η
local notation "R[" η "]" => OrbitHorzAt I η (1 : G)
local notation "J[" η "]" => 𝓘(ℝ,R[η])
local notation "JD" => 𝓘(ℝ,D)

scoped instance nativeOrbitChartsInst (ξ : D) : ChartedSpace R[ξ] Q[ξ] :=
  nativeOrbitChartedSpace (G := G) I ξ

open scoped CannasHarness.Smooth.Ch22HW17.NativeGroup

scoped instance nativeOrbitSmoothInst (ξ : D) : IsManifold J[ξ] ∞ Q[ξ] :=
  nativeOrbitIsManifold (G := G) I ξ

private theorem orbitChart_inMaximalAtlas (ξ : D) (g : G) :
    nativeTranslatedOrbitChart I ξ g ∈ maximalAtlas J[ξ] ∞ Q[ξ] :=
  subset_maximalAtlas ⟨g,rfl⟩

private theorem orbitChart_nativeDifferentiable (ξ : D) (g : G) :
    (nativeTranslatedOrbitChart I ξ g).MDifferentiable J[ξ] J[ξ] :=
  mdifferentiable_of_mem_atlas ⟨g,rfl⟩

theorem actualNativeOrbitProjection_smooth (ξ : D) :
    ContMDiff I J[ξ] ∞ (nativeOrbitProjection (G := G) I ξ) := by
  intro g
  let p := nativeOrbitProjection (G := G) I ξ
  let P := actualBaseOrbitSection (G := G) I ξ
  let e := nativeTranslatedOrbitChart I ξ g
  let C := P.horiz.comp (actualCoadjointOperator I g⁻¹)
  have hx : p g ∈ e.source := nativeTranslatedOrbitChart_base I ξ g
  have hψ : ContMDiffAt J[ξ] J[ξ] ∞ e.symm (e (p g)) :=
    contMDiffAt_symm_of_mem_maximalAtlas (orbitChart_inMaximalAtlas I ξ g) (e.map_source hx)
  have h : ContMDiffAt I J[ξ] ∞ (e ∘ p) g :=
    (C.contDiff (n := ∞)).contMDiff.contMDiffAt.comp g
      (actualCoadjointOrbit_smooth (G := G) I ξ).contMDiffAt
  apply (hψ.comp g h).congr_of_eventuallyEq
  have hN := (nativeOrbitProjection_continuous (G := G) I ξ).continuousAt
    (e.open_source.mem_nhds hx)
  filter_upwards [hN] with b hb
  exact (e.left_inv hb).symm

theorem actualNativeOrbitValue_smooth (ξ : D) :
    ContMDiff J[ξ] JD ∞ (nativeOrbitValue (G := G) I ξ) := by
  intro q
  obtain ⟨g,rfl⟩ := nativeOrbitProjection_surjective (G := G) I ξ q
  let p := nativeOrbitProjection (G := G) I ξ
  let P := actualBaseOrbitSection (G := G) I ξ
  let e := nativeTranslatedOrbitChart I ξ g
  let r₀ := e (p g)
  have hx : p g ∈ e.source := nativeTranslatedOrbitChart_base I ξ g
  have hr : r₀ ∈ P.V := e.map_source hx
  have he : ContMDiffAt J[ξ] J[ξ] ∞ e (p g) :=
    contMDiffAt_of_mem_maximalAtlas (orbitChart_inMaximalAtlas I ξ g) hx
  have hs : ContMDiffAt J[ξ] I ∞ (fun r => g * P.sectionFun r) r₀ :=
    (contMDiff_mul_left (I := I) (n := ∞)).contMDiffAt.comp r₀
      ((P.sectionSmooth r₀ hr).contMDiffAt (P.openV.mem_nhds hr))
  have h : ContMDiffAt J[ξ] JD ∞ (nativeOrbitValue (G := G) I ξ ∘ e.symm) r₀ :=
    (actualCoadjointOrbit_smooth (G := G) I ξ).contMDiffAt.comp r₀ hs
  apply (h.comp (p g) he).congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with w hw
  change nativeOrbitValue I ξ w = nativeOrbitValue I ξ (e.symm (e w))
  rw [e.left_inv hw]

/-- The native smooth map of the orbit into the original dual is
infinitesimally injective. Its topology need not be the subspace topology. -/
theorem actualNativeOrbitValue_derivative_injective (ξ : D) (q : Q[ξ]) :
    Function.Injective (show R[ξ] →L[ℝ] D from mfderiv J[ξ] JD (nativeOrbitValue I ξ) q) := by
  obtain ⟨g,rfl⟩ := nativeOrbitProjection_surjective (G := G) I ξ q
  let p := nativeOrbitProjection (G := G) I ξ
  let V := nativeOrbitValue (G := G) I ξ
  let P := actualBaseOrbitSection (G := G) I ξ
  let e := nativeTranslatedOrbitChart I ξ g
  let C := P.horiz.comp (actualCoadjointOperator I g⁻¹)
  have hx : p g ∈ e.source := nativeTranslatedOrbitChart_base I ξ g
  have hC : MDifferentiableAt JD J[ξ] C (V (p g)) :=
    (C.hasFDerivAt (x := V (p g))).hasMFDerivAt.mdifferentiableAt
  have hV : MDifferentiableAt J[ξ] JD V (p g) :=
    (actualNativeOrbitValue_smooth I ξ).contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_comp (p g) hC hV
  have hC' : mfderiv JD J[ξ] C (V (p g)) = C := by
    rw [mfderiv_eq_fderiv]
    exact C.hasFDerivAt.fderiv
  rw [hC'] at h
  let dV : R[ξ] →L[ℝ] D := mfderiv J[ξ] JD V (p g)
  let dE : R[ξ] →L[ℝ] R[ξ] := mfderiv J[ξ] J[ξ] e (p g)
  change dE = C.comp dV at h
  have hd : Function.Injective dE := (orbitChart_nativeDifferentiable I ξ g).mfderiv_injective hx
  intro a b hEq
  apply hd
  rw [h]
  exact congrArg C hEq

/-- The tangent map of the actual quotient projection is onto at every
original group point, by differentiating the constructed local section. -/
theorem actualNativeOrbitProjection_derivative_surjective (ξ : D) (g : G) :
    Function.Surjective (show E →L[ℝ] R[ξ] from
      mfderiv I J[ξ] (nativeOrbitProjection (G := G) I ξ) g) := by
  let p := nativeOrbitProjection (G := G) I ξ
  let P := actualBaseOrbitSection (G := G) I ξ
  let e := nativeTranslatedOrbitChart I ξ g
  let r₀ := e (p g)
  let S : R[ξ] → G := fun r => g * P.sectionFun r
  have hx : p g ∈ e.source := nativeTranslatedOrbitChart_base I ξ g
  have hrt : r₀ ∈ e.target := e.map_source hx
  have hr : r₀ ∈ P.V := hrt
  have h0 : S r₀ = g := by
    have hr0 : r₀ = P.horiz (actualCoadjoint I (1 : G) ξ) := by
      change nativeTranslatedOrbitCoord I ξ g (p g) = _
      have h := nativeTranslatedOrbitCoord_projection_mul I ξ g (1 : G)
      rwa [mul_one] at h
    change g * P.sectionFun r₀ = g
    rw [hr0,P.baseExact,mul_one]
  have hS : MDifferentiableAt J[ξ] I S r₀ :=
    ((contMDiff_mul_left (I := I) (n := ∞)).contMDiffAt.comp r₀
      ((P.sectionSmooth r₀ hr).contMDiffAt (P.openV.mem_nhds hr))).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt I J[ξ] p (S r₀) :=
    (actualNativeOrbitProjection_smooth I ξ).contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_comp r₀ hp hS
  have eqp : p ∘ S = (e.symm : R[ξ] → Q[ξ]) := rfl
  rw [eqp,h0] at h
  have hsur : Function.Surjective (show R[ξ] →L[ℝ] R[ξ] from mfderiv J[ξ] J[ξ] e.symm r₀) :=
    (orbitChart_nativeDifferentiable I ξ g).symm.mfderiv_surjective hrt
  intro b
  obtain ⟨a,ha⟩ := hsur b
  let dS : R[ξ] →L[ℝ] E := mfderiv J[ξ] I S r₀
  refine ⟨dS a,?_⟩
  have hh := congrArg (fun T : R[ξ] →L[ℝ] R[ξ] => T a) h.symm
  exact hh.trans ha

#print axioms actualNativeOrbitProjection_smooth
#print axioms actualNativeOrbitValue_smooth
#print axioms actualNativeOrbitValue_derivative_injective
#print axioms actualNativeOrbitProjection_derivative_surjective
end CannasHarness.Smooth.Ch22HW17.NativeGroup
