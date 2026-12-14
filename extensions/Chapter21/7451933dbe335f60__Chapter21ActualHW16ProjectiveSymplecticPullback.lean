import CannasHarness.Chapter21ActualHW16ProjectiveOrbitDiffeomorph
import CannasHarness.Chapter21ActualHW16NativeOrbitSignedPullback
import CannasHarness.Chapter27NativeSmoothClosedPullback
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! The genuine projective symplectic forms at the end of HW16(4).
The already verified signed orbit chart forms are assembled as the exact
fiberwise tensor used by the original one-outlier diffeomorphism.
-/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000
noncomputable section
open Matrix Set Function Filter Topology IsManifold ContinuousAlternatingMap
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch21HW16.OneOutlierForms
open NativeOrbitProjection Ch27NativePullback
open scoped CannasHarness.Smooth.Ch21HW16

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "G" => Matrix.unitaryGroup ι ℂ
local notation "H" => selfAdjoint M
local notation "O[" ξ "]" => (MulAction.orbit G ξ : Type _)
local notation "T[" ξ "]" => (hw16LiftableOrbitVelocities ξ : Type _)
local notation "IO[" ξ "]" => 𝓘(ℝ,T[ξ])
local notation "P" => Projectivization ℂ (ι → ℂ)
local notation "F[" i "]" => hw16ProjectiveModel i
local notation "IP[" i "]" => 𝓘(ℝ,F[i])
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
attribute [local instance] hw16OrbitNativeChartedSpace homework16_3_actual_orbit_isManifold
attribute [local instance] hw16ProjectiveAffineChartedSpace hw16ProjectiveAffine_isManifold
local instance : ContinuousSMul ℝ H :=
  inferInstanceAs (ContinuousSMul ℝ (selfAdjoint.submodule ℝ M))
local instance nativeOrbitModelFiniteDimensional (ξ : H) : FiniteDimensional ℝ T[ξ] := by
  letI := hw16HermitianFiniteDimensional_real (ι:=ι)
  exact inferInstanceAs (FiniteDimensional ℝ (hw16LiftableOrbitVelocities ξ))

/-- Use exactly the existing form in the chart centered at the actual point,
not a newly assigned symplectic form on the orbit. -/
def nativeSignedOrbitForm (ξ : H) : Form T[ξ] O[ξ] 2 :=
  fun y => hw16OrbitNativeChartTwoForm ξ y 0

private theorem nativeSignedOrbitForm_inChart (ξ : H) (y : O[ξ]) (x : T[ξ])
    (hx : x ∈ (hw16OrbitNativeChart ξ y).target) :
    Form.inChart (nativeSignedOrbitForm ξ) y x = hw16OrbitNativeChartTwoForm ξ y x := by
  let e := hw16OrbitNativeChart ξ y
  let z : O[ξ] := e.symm x
  let f := hw16OrbitNativeChart ξ z
  let c := e.symm.trans f
  have hc : x ∈ c.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hx,hw16OrbitNativeChart_source_self ξ z⟩
  have hval : c x = 0 := by
    change f z = 0
    exact hw16OrbitNativeChart_self ξ z
  have he : e = chartAt T[ξ] y := rfl
  have hd : MDifferentiableAt IO[ξ] IO[ξ] e.symm x := by
    rw [he]
    exact ((contMDiffOn_chart_symm (I := IO[ξ]) (n := ∞) x hx).contMDiffAt
      (e.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have hf : extChartAt IO[ξ] z = f.toPartialEquiv := by
    rw [extChartAt,OpenPartialHomeomorph.extend,modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl]
    rfl
  have hD : (show T[ξ] →L[ℝ] T[ξ] from mfderiv IO[ξ] IO[ξ] e.symm x) = fderiv ℝ c x := by
    rw [hd.mfderiv,ModelWithCorners.range_eq_univ,fderivWithin_univ]
    unfold writtenInExtChartAt
    rw [extChartAt_model_space_eq_id,hf]
    rfl
  apply ContinuousAlternatingMap.ext
  intro vs
  have hvs : ![vs 0,vs 1] = vs := by funext i; fin_cases i <;> rfl
  rw [← hvs]
  let D := fderiv ℝ c x
  have hpair : D ∘ ![vs 0,vs 1] = ![D (vs 0),D (vs 1)] := by
    funext i
    fin_cases i <;> rfl
  change hw16OrbitNativeChartTwoForm ξ z 0
    ((show T[ξ] →L[ℝ] T[ξ] from mfderiv IO[ξ] IO[ξ] e.symm x) ∘ ![vs 0,vs 1]) = _
  have hD' : (show T[ξ] →L[ℝ] T[ξ] from mfderiv IO[ξ] IO[ξ] e.symm x) ∘ ![vs 0,vs 1] =
      D ∘ ![vs 0,vs 1] := by
    funext k
    exact congrArg (fun L : T[ξ] →L[ℝ] T[ξ] => L (![vs 0,vs 1] k)) hD
  rw [hD',hpair,← hval]
  exact hw16OrbitNativeTransition_preserves_twoForm ξ y z x hc (vs 0) (vs 1)

private theorem nativeSignedOrbitForm_smooth (ξ : H) : Form.IsSmooth (nativeSignedOrbitForm ξ) :=
  fun y => (hw16OrbitNativeChartTwoForm_smooth ξ y).congr
    (fun x hx => nativeSignedOrbitForm_inChart ξ y x hx)

private theorem nativeSignedOrbitForm_closed (ξ : H) : Form.IsClosed (nativeSignedOrbitForm ξ) := by
  intro y x hx
  let e := hw16OrbitNativeChart ξ y
  have h : Form.inChart (nativeSignedOrbitForm ξ) y =ᶠ[𝓝 x]
      hw16OrbitNativeChartTwoForm ξ y := by
    filter_upwards [e.open_target.mem_nhds hx] with z hz
    exact nativeSignedOrbitForm_inChart ξ y z hz
  change extDerivWithin (Form.inChart (nativeSignedOrbitForm ξ) y) e.target x = 0
  rw [extDerivWithin,fderivWithin_of_mem_nhds (e.open_target.mem_nhds hx)]
  change extDeriv (Form.inChart (nativeSignedOrbitForm ξ) y) x = 0
  exact h.extDeriv.self_of_nhds.trans (hw16OrbitNativeChartTwoForm_closed ξ y x hx)

private theorem nativeSignedOrbitForm_nondegenerate (ξ : H) :
    Form.IsNondegenerate (nativeSignedOrbitForm ξ) :=
  fun y u h => hw16OrbitNativeChartTwoForm_nondegenerate ξ y 0
    (orbitNativeChart_zero_mem_target ξ y) u h

/-- The exact original orbit form, bundled using its proved coefficients
and their compatibility in the original inherited atlas. -/
def nativeSignedOrbitSymplectic (ξ : H) : SymplecticForm T[ξ] O[ξ] :=
  ⟨nativeSignedOrbitForm ξ,nativeSignedOrbitForm_smooth ξ,
    nativeSignedOrbitForm_closed ξ,nativeSignedOrbitForm_nondegenerate ξ⟩

/-- The pair-indexed form on the actual projective quotient: pull back the
original form by the actual one-outlier spectral diffeomorphism. -/
def hw16OneOutlierProjectiveForm (i₀ : ι) (a b : ℝ) (hab : a ≠ b) : Form F[i₀] P 2 :=
  Form.pullback (E := F[i₀]) (homework16_4_oneOutlier_projectiveDiffeomorph i₀ a b hab)
    (nativeSignedOrbitForm (hw16OneOutlierBase i₀ a b))

private theorem projectiveForm_nondegenerate (i₀ : ι) (a b : ℝ) (hab : a ≠ b) :
    Form.IsNondegenerate (hw16OneOutlierProjectiveForm i₀ a b hab) := by
  intro p u hu
  let ξ := hw16OneOutlierBase i₀ a b
  let f := homework16_4_oneOutlier_projectiveDiffeomorph i₀ a b hab
  let D : F[i₀] ≃L[ℝ] T[ξ] := f.mfderivToContinuousLinearEquiv (by simp) p
  apply D.injective
  have ht : D u = 0 := by
    apply nativeSignedOrbitForm_nondegenerate ξ (f p) (D u)
    intro w
    obtain ⟨v,rfl⟩ := D.surjective w
    have h := hu v
    have he : D ∘ ![u,v] = ![D u,D v] := by funext k; fin_cases k <;> rfl
    change nativeSignedOrbitForm ξ (f p) (D ∘ ![u,v]) = 0 at h
    change nativeSignedOrbitForm ξ (f p) ![D u,D v] = 0
    rwa [he] at h
  exact ht.trans D.map_zero.symm

/-- Original HW16(4), pp. 132: each ordered pair of distinct real
eigenvalues supplies a genuine smooth closed nondegenerate form on the
same native projectivization. The form has the original sign. -/
def homework16_4_projectivePairSymplectic (i₀ : ι) (a b : ℝ) (hab : a ≠ b) :
    SymplecticForm F[i₀] P := by
  let ξ := hw16OneOutlierBase i₀ a b
  let f := homework16_4_oneOutlier_projectiveDiffeomorph i₀ a b hab
  exact ⟨hw16OneOutlierProjectiveForm i₀ a b hab,
    native_pullback_smooth f f.contMDiff _ (nativeSignedOrbitForm_smooth ξ),
    native_pullback_closed f f.contMDiff _ (nativeSignedOrbitForm_smooth ξ)
      (nativeSignedOrbitForm_closed ξ),projectiveForm_nondegenerate i₀ a b hab⟩

theorem homework16_4_projectivePair_isSymplectomorphism (i₀ : ι) (a b : ℝ) (hab : a ≠ b) :
    IsSymplectomorphism (homework16_4_projectivePairSymplectic i₀ a b hab)
      (nativeSignedOrbitSymplectic (hw16OneOutlierBase i₀ a b))
      (homework16_4_oneOutlier_projectiveDiffeomorph i₀ a b hab) := rfl

#print axioms nativeSignedOrbitForm_inChart
#print axioms homework16_4_projectivePairSymplectic
#print axioms homework16_4_projectivePair_isSymplectomorphism
end CannasHarness.Smooth.Ch21HW16.OneOutlierForms
