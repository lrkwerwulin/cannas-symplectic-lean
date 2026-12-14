import CannasHarness.Chapter30MarkedActualRecenteredChartChoice
import CannasHarness.Chapter30MarkedActualAffineSecondChain

/-! The real level decoder from the exact recentered moment chart
has the native inclusion as its full derivative at the center. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
set_option maxRecDepth 2048
set_option Elab.async false

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Function Filter
open scoped ContDiff Topology

section General
variable {V F K : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- An actual smooth level parametrization germ together with its
verified affine tangent insertion. This does not supply a second jet. -/
structure MarkedActualLevelParametrizationGerm (μ : V → F) (q : V)
    (γ : K → V) (j : K →L[ℝ] V) : Prop where
  center : γ 0 = q
  smoothAt : ContDiffAt ℝ 2 γ 0
  momentSmoothAt : ContDiffAt ℝ 2 μ q
  actualLevel : (μ ∘ γ) =ᶠ[𝓝 0] (fun _ => μ q)
  jet : HasFDerivAt γ j 0

/-- Data on the literal zero slice of a normalized chart, verified on
the preimage of the actual chart target under the vertical inclusion. -/
theorem marked_actual_normalized_level_decode_germ
    {μ : V → F} {q : V} {a : OpenPartialHomeomorph V (F × K)}
    {R : F →L[ℝ] V} {j : K →L[ℝ] V}
    (C : MarkedNormalizedActualMomentChart μ q a R j) :
    MarkedActualLevelParametrizationGerm μ q (markedLevelPoint a 0) j := by
  let u := ContinuousLinearMap.inr ℝ F K
  let γ := markedLevelPoint a 0
  have hU : (0,0) ∈ a.target := C.centerValue ▸ a.map_source C.centerMem
  have hAI : ContDiffAt ℝ ∞ a.symm (0,0) :=
    C.inverseSmooth.contDiffAt (a.open_target.mem_nhds hU)
  have hGInf : ContDiffAt ℝ ∞ γ 0 :=
    hAI.comp (f := u) 0 u.contDiff.contDiffAt
  have hμopen : ContDiffOn ℝ ∞ μ a.source := by
    have hF : ContDiffOn ℝ ∞ (fun z : V => (a z).1) a.source :=
      (ContinuousLinearMap.fst ℝ F K).contDiff.comp_contDiffOn C.forwardSmooth
    exact (contDiffOn_const.add hF).congr C.momentCoordinate
  have hMInf : ContDiffAt ℝ ∞ μ q := hμopen.contDiffAt (a.open_source.mem_nhds C.centerMem)
  have hZero : γ 0 = q :=
    (congrArg (fun z : F × K => a.symm z) C.centerValue).symm.trans (a.left_inv C.centerMem)
  have hE : (μ ∘ γ) =ᶠ[𝓝 0] fun _ => μ q := by
    have hw : u ⁻¹' a.target ∈ 𝓝 (0 : K) :=
      u.continuous.continuousAt.preimage_mem_nhds (a.open_target.mem_nhds hU)
    filter_upwards [hw] with k hk
    have hk₀ : (0,k) ∈ a.target := hk
    have hInv : a (γ k) = (0,k) := a.right_inv hk₀
    exact (C.momentCoordinate _ (a.map_target hk₀)).trans
      ((congrArg (fun z : F × K => μ q+z.1) hInv).trans (add_zero _))
  let I := fderiv ℝ a.symm (0,0)
  have hi : HasFDerivAt a.symm I (0,0) := (hAI.differentiableAt (by simp)).hasFDerivAt
  have h : HasFDerivAt γ (I.comp u) 0 := hi.comp (f := u) 0 u.hasFDerivAt
  have hEq : I.comp u = j := by
    apply ContinuousLinearMap.ext
    intro k
    change fderiv ℝ a.symm (0,0) (0,k) = j k
    rw [marked_actual_normalized_moment_chart_inverse_jet a (μ q) C.momentCoordinate
      C.forwardSmooth C.inverseSmooth C.centerMem C.centerValue R j C.verticalJet C.rightLiftJet,
      map_zero,zero_add]
  have hn : (2 : ℕ∞ω) ≤ ∞ := by
    change ((2 : ENat) : ℕ∞ω) ≤ ∞
    exact WithTop.coe_le_coe.mpr le_top
  exact ⟨hZero,hGInf.of_le hn,hMInf.of_le hn,hE,hEq ▸ h⟩

end General

section Actual
variable {X Y F K : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
variable {e : OpenPartialHomeomorph X Y} {μ₀ : X → F} {μ₁ : Y → F} {c : F} {q : X}
variable {a : OpenPartialHomeomorph X (F × K)} {b : OpenPartialHomeomorph Y (F × K)}
local notation "Kq" => (LinearMap.ker (ContinuousLinearMap.toLinearMap (fderiv ℝ μ₀ q)))

/-- The actual source-level parametrization selected by the previous
native recenter, decoded at its zero moment coordinate. -/
def markedActualNativeLevelDecode
    (C : MarkedActualMomentOverlapPair e μ₀ μ₁ c a b) (hq : q ∈ a.source) : Kq → X :=
  markedLevelPoint (markedActualNativeChoiceSource C hq) 0

theorem marked_actual_native_level_decode_germ
    (C : MarkedActualMomentOverlapPair e μ₀ μ₁ c a b) (hq : q ∈ a.source) :
    MarkedActualLevelParametrizationGerm μ₀ q (markedActualNativeLevelDecode C hq)
      (fderiv ℝ μ₀ q).toLinearMap.ker.subtypeL :=
  marked_actual_normalized_level_decode_germ (marked_actual_native_choice_recenter_data C hq).1

end Actual

end Cannas.ActualCoisotropicAffine
