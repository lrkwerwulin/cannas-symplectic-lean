import CannasHarness.Chapter11ViterboAffineComplementMinimizer
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! Continuous complement minimization for Viterbo's reduction.
The minimizer is Lipschitz from strong monotonicity, while the reduced
function has a genuine Fréchet derivative without differentiating
the minimizer map. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 65000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Set Function Filter Topology Asymptotics
open scoped NNReal

namespace CannasHarness.Smooth.Ch11ViterboAffineMinimizerLipschitzEnvelope
open Ch11ViterboAffineComplementMinimizer

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def viterboMinimizerLipschitzConstant (C : ℝ≥0) (c : ℝ) (hc : 0<c) : ℝ≥0 :=
  ⟨(C:ℝ)/(2*c),div_nonneg C.2 (by positivity)⟩

theorem viterbo_affine_complement_minimizer_lipschitz (F : X→ℝ) (D : X→X→L[ℝ]ℝ)
    (hD : ∀x,HasFDerivAt F (D x) x) (W : Submodule ℝ X) [CompleteSpace W] {c : ℝ}
    (hc : 0<c) (hS : ViterboSubspaceSupport F D W c) {C : ℝ≥0} (hLip : LipschitzWith C D) :
    LipschitzWith (viterboMinimizerLipschitzConstant C c hc)
      (viterboAffineComplementMinimizer F D hD W hc hS) := by
  let m := viterboAffineComplementMinimizer F D hD W hc hS
  apply LipschitzWith.of_dist_le_mul
  intro g h
  rw [dist_eq_norm,dist_eq_norm]
  change ‖m g-m h‖≤((C:ℝ)/(2*c))*‖g-h‖
  let δ : W := m g-m h
  let y := g+(m h:X)
  let b := h+(m h:X)
  have hy : y+(δ:X)=g+(m g:X) := by
    dsimp [y,δ]; abel
  have h₀ (z : X) (w : W) : D (z+(m z:X)) (w:X)=0 :=
    (viterbo_affine_minimizer_spec F D hD W hc hS z).2 w
  have hMon := viterbo_subspace_derivative_strong_monotone F D W hS y δ
  rw [hy] at hMon
  change 2*c*‖δ‖^2≤D (g+(m g:X)) (δ:X)-D y (δ:X) at hMon
  rw [h₀,zero_sub] at hMon
  have habs : -D y (δ:X)≤‖D b-D y‖*‖δ‖ := by
    have he : -D y (δ:X)=(D b-D y) (δ:X) := by
      change -D y (δ:X)=D (h+(m h:X)) (δ:X)-D y (δ:X)
      rw [h₀,zero_sub]
    rw [he]
    calc
      _≤‖(D b-D y) (δ:X)‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _≤_ := (D b-D y).le_opNorm (δ:X)
  have hDiff : ‖D b-D y‖≤(C:ℝ)*‖g-h‖ := by
    have he : b-y=h-g := by dsimp [b,y]; abel
    have hh := hLip.dist_le_mul b y
    rwa [dist_eq_norm,dist_eq_norm,he,norm_sub_rev h g] at hh
  have hMass := hMon.trans (habs.trans (mul_le_mul_of_nonneg_right hDiff (norm_nonneg _)))
  change ‖δ‖≤((C:ℝ)/(2*c))*‖g-h‖
  by_cases hδ0 : δ=0
  · rw [hδ0,norm_zero]
    positivity
  · have hδ := norm_pos_iff.mpr hδ0
    have hpos : 0<2*c := by positivity
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hpos).mpr
    apply (mul_le_mul_iff_left₀ hδ).mp
    linarith only [hMass]

def viterboAffineEnvelope (F : X→ℝ) (D : X→X→L[ℝ]ℝ)
    (hD : ∀x,HasFDerivAt F (D x) x) (W : Submodule ℝ X) [CompleteSpace W] {c : ℝ}
    (hc : 0<c) (hS : ViterboSubspaceSupport F D W c) (g : X) : ℝ :=
  F (g+(viterboAffineComplementMinimizer F D hD W hc hS g:X))

theorem viterbo_affine_envelope_hasFDerivAt (F : X→ℝ) (D : X→X→L[ℝ]ℝ)
    (hD : ∀x,HasFDerivAt F (D x) x) (W : Submodule ℝ X) [CompleteSpace W] {c : ℝ}
    (hc : 0<c) (hS : ViterboSubspaceSupport F D W c) {C : ℝ≥0} (hLip : LipschitzWith C D)
    (g : X) :
    let m := viterboAffineComplementMinimizer F D hD W hc hS
    HasFDerivAt (viterboAffineEnvelope F D hD W hc hS) (D (g+(m g:X))) g := by
  let m := viterboAffineComplementMinimizer F D hD W hc hS
  let Dm : ℝ≥0 := viterboMinimizerLipschitzConstant C c hc
  have hm : LipschitzWith Dm m := viterbo_affine_complement_minimizer_lipschitz F D hD W hc hS hLip
  let x := g+(m g:X)
  let η : X→X := fun u=>u+((m (g+u)-m g:W):X)
  have hcont : Continuous η := by
    exact continuous_id.add (W.subtypeL.continuous.comp
      ((hm.continuous.comp (continuous_const.add continuous_id)).sub continuous_const))
  have hη : Tendsto η (𝓝 0) (𝓝 0) := by
    have h0 : η 0=0 := by simp [η]
    simpa only [h0] using (hcont.continuousAt : ContinuousAt η 0).tendsto
  have hηL (u : X) : ‖η u‖≤(1+(Dm:ℝ))*‖u‖ := by
    have hb := hm.dist_le_mul (g+u) g
    rw [dist_eq_norm,dist_eq_norm,add_sub_cancel_left] at hb
    calc
      _≤‖u‖+‖((m (g+u)-m g:W):X)‖ := norm_add_le _ _
      _≤‖u‖+(Dm:ℝ)*‖u‖ := add_le_add_right hb _
      _=_ := by ring
  have hx (u : X) : x+η u=g+u+(m (g+u):X) := by
    dsimp [x,η]; abel
  have hDη (u : X) : D x (η u)=D x u := by
    have h0 : D x ((m (g+u)-m g:W):X)=0 :=
      (viterbo_affine_minimizer_spec F D hD W hc hS g).2 _
    change D x (u+((m (g+u)-m g:W):X))=D x u
    rw [map_add,h0,add_zero]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε he
  have hDen : 0<1+(Dm:ℝ) := by positivity
  have hε : 0<ε/(1+(Dm:ℝ)) := div_pos he hDen
  have hO := (isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp (hD x))) hε
  filter_upwards [hη.eventually hO] with u hu
  change ‖F (g+u+(m (g+u):X))-F x-D x u‖≤ε*‖u‖
  rw [←hx,←hDη]
  calc
    _≤(ε/(1+(Dm:ℝ)))*‖η u‖ := hu
    _≤(ε/(1+(Dm:ℝ)))*((1+(Dm:ℝ))*‖u‖) := mul_le_mul_of_nonneg_left (hηL u) hε.le
    _=_ := by field_simp

#print axioms viterbo_affine_complement_minimizer_lipschitz
#print axioms viterbo_affine_envelope_hasFDerivAt
end CannasHarness.Smooth.Ch11ViterboAffineMinimizerLipschitzEnvelope
