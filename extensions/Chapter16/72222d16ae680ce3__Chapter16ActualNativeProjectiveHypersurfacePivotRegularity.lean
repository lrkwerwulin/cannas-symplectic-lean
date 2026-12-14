import CannasHarness.Chapter16ActualHomogeneousPivotJet
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! After the exact mutually compatible first derivatives in the original
pivot windows, both covectors really live on the same native projective
tangent space. They differ there by the same nonzero scalar at each zero. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000
noncomputable section
open Set Function Filter IsManifold ChartedSpace
open scoped Topology ContDiff Manifold
namespace CannasHarness.Ch16RegularProjectiveHypersurface
open Chapter24ActualOrdinaryProjectiveAtlas Chapter24ActualOrdinaryProjectivePivots

local notation "Q" => ActualOrdinaryProjective
local notation "V" => OrdinaryProjectiveModel
local notation "C" => ordinaryStdChart
@[reducible] local instance instProjectivePivotJetAtlas (d : ℕ) : ChartedSpace (V d) (Q d) :=
  actualOrdinaryProjectiveChartedSpace d
local instance (d : ℕ) : IsManifold 𝓘(ℂ,V d) ω (Q d) :=
  actualOrdinaryProjective_isManifold d

variable {d k : ℕ}
local notation "I" => 𝓘(ℂ,V d)

theorem actualNativeProjectivePivot_complex_mdifferentiable (i : Fin (d+1)) :
    (C i).MDifferentiable I I := by
  apply mdifferentiable_of_mem_atlas
  exact mem_range_self i

/-- The literal tangent derivative of the original j-chart is the
derivative of the actual i→j transition composed with the i-coordinate map. -/
theorem actualNativeProjectivePivot_complex_mfderiv_transition (i j : Fin (d+1)) (p : Q d)
    (hi : p ∈ (C i).source) (hj : p ∈ (C j).source) :
    mfderiv I I (C j : Q d → V d) p =
      (fderiv ℂ (homogeneousPivotTransition i j : V d → V d) (C i p)).comp
        (mfderiv I I (C i : Q d → V d) p) := by
  let T := homogeneousPivotTransition i j
  have hT := homogeneousPivotTransition_differentiableAt i j (C i p)
    (homogeneousPivotTransition_mem i j p hi hj)
  have hCi := ((actualNativeProjectivePivot_complex_mdifferentiable i).1 p hi).mdifferentiableAt
    ((C i).open_source.mem_nhds hi)
  have h := hT.hasFDerivAt.hasMFDerivAt.comp p hCi.hasMFDerivAt
  have he : (C j : Q d → V d) =ᶠ[𝓝 p] (T : V d → V d) ∘ (C i : Q d → V d) :=
    Filter.mem_of_superset ((C i).open_source.mem_nhds hi)
      (fun q hq => (homogeneousPivotTransition_forward i j q hq).symm)
  exact (h.congr_of_eventuallyEq he).mfderiv

def actualNativeProjectiveDehomCovector (P : ActualHomogeneousPolynomial (d+1) k)
    (i : Fin (d+1)) (p : Q d) : TangentSpace I p →L[ℂ] ℂ :=
  (fderiv ℂ (actualHomogeneousDehomogenize P i) (C i p)).comp
    (mfderiv I I (C i : Q d → V d) p)

theorem actualNativeProjectiveDehomCovector_mfderiv (P : ActualHomogeneousPolynomial (d+1) k)
    (i : Fin (d+1)) (p : Q d) (hi : p ∈ (C i).source) :
    mfderiv I 𝓘(ℂ,ℂ) (actualHomogeneousDehomogenize P i ∘ (C i : Q d → V d)) p =
      actualNativeProjectiveDehomCovector P i p := by
  have hCi := ((actualNativeProjectivePivot_complex_mdifferentiable i).1 p hi).mdifferentiableAt
    ((C i).open_source.mem_nhds hi)
  have hf := (actualHomogeneousDehomogenize_analytic P i).differentiable (by simp) (C i p)
  exact (hf.hasFDerivAt.hasMFDerivAt.comp p hCi.hasMFDerivAt).mfderiv

/-- Native rescaling at the actual zero, on the one and same tangent fiber. -/
theorem actualNativeProjectiveDehomCovector_transition (P : ActualHomogeneousPolynomial (d+1) k)
    (i j : Fin (d+1)) (p : Q d) (hi : p ∈ (C i).source) (hj : p ∈ (C j).source)
    (hp : p ∈ actualHomogeneousProjectiveZero P) :
    actualNativeProjectiveDehomCovector P j p =
      homogeneousPivotPower k i j (C i p) • actualNativeProjectiveDehomCovector P i p := by
  let T := homogeneousPivotTransition i j
  let z := C i p
  let A : TangentSpace I p →L[ℂ] V d := mfderiv I I (C i : Q d → V d) p
  let B : TangentSpace I p →L[ℂ] V d := mfderiv I I (C j : Q d → V d) p
  let H := fderiv ℂ (T : V d → V d) z
  let f := actualHomogeneousDehomogenize P i
  let g := actualHomogeneousDehomogenize P j
  have hB : B = H.comp A := actualNativeProjectivePivot_complex_mfderiv_transition i j p hi hj
  have hzero := (actualHomogeneousDehomogenize_chart_zero_iff P i p hi).mp hp
  have hder := actualHomogeneousDehomogenize_transition_fderiv_at_zero P i j z
    (homogeneousPivotTransition_mem i j p hi hj) hzero
  change (fderiv ℂ g (T z)).comp H = homogeneousPivotPower k i j z • fderiv ℂ f z at hder
  have hT : T z = C j p := homogeneousPivotTransition_forward i j p hi
  rw [hT] at hder
  apply ContinuousLinearMap.ext
  intro u
  change fderiv ℂ g (C j p) (B u) =
    homogeneousPivotPower k i j z * fderiv ℂ f z (A u)
  calc
    _ = fderiv ℂ g (C j p) (H (A u)) :=
      congrArg (fderiv ℂ g (C j p)) (DFunLike.congr_fun hB u)
    _ = _ := DFunLike.congr_fun hder (A u)

theorem actualNativeProjectiveDehomCovector_same_kernel (P : ActualHomogeneousPolynomial (d+1) k)
    (i j : Fin (d+1)) (p : Q d) (hi : p ∈ (C i).source) (hj : p ∈ (C j).source)
    (hp : p ∈ actualHomogeneousProjectiveZero P) (u : TangentSpace I p) :
    actualNativeProjectiveDehomCovector P j p u = 0 ↔
      actualNativeProjectiveDehomCovector P i p u = 0 := by
  have hd := DFunLike.congr_fun (actualNativeProjectiveDehomCovector_transition P i j p hi hj hp) u
  change actualNativeProjectiveDehomCovector P j p u =
    homogeneousPivotPower k i j (C i p) * actualNativeProjectiveDehomCovector P i p u at hd
  rw [hd,mul_eq_zero]
  exact or_iff_right (homogeneousPivotPower_ne_zero i j (C i p)
    (homogeneousPivotTransition_mem i j p hi hj))

theorem actualNativeProjectiveDehomCovector_nonzero_iff (P : ActualHomogeneousPolynomial (d+1) k)
    (i : Fin (d+1)) (p : Q d) (hi : p ∈ (C i).source) :
    actualNativeProjectiveDehomCovector P i p ≠ 0 ↔
      fderiv ℂ (actualHomogeneousDehomogenize P i) (C i p) ≠ 0 := by
  constructor
  · intro h hzero
    apply h
    unfold actualNativeProjectiveDehomCovector
    rw [hzero,ContinuousLinearMap.zero_comp]
  · intro h hzero
    apply h
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨u,rfl⟩ := ((actualNativeProjectivePivot_complex_mdifferentiable i).mfderiv_bijective hi).surjective v
    exact DFunLike.congr_fun hzero u

#print axioms actualNativeProjectivePivot_complex_mfderiv_transition
#print axioms actualNativeProjectiveDehomCovector
#print axioms actualNativeProjectiveDehomCovector_mfderiv
#print axioms actualNativeProjectiveDehomCovector_transition
#print axioms actualNativeProjectiveDehomCovector_same_kernel
#print axioms actualNativeProjectiveDehomCovector_nonzero_iff
end CannasHarness.Ch16RegularProjectiveHypersurface
