import CannasHarness.Chapter11HoferNativeClosedChartBufferNoFirstExit

/-! The entire actual straight path from a seam center to a closed
left point stays in the left half-ball. Under the inverse-chart
speed bound only where the chart is true, the first-exit result
supplies a closed left window of explicit uniform positive radius. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1300000
noncomputable section
open Set Metric Function Filter
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

def nativeHoferChartStayRadius (outer inner buffer speed : ℝ) : ℝ :=
  min outer ((buffer-inner)/(2*(1+speed)))

theorem native_hofer_chart_stay_radius_budget
    (outer inner buffer speed : ℝ) (hOuter : 0<outer)
    (hGap : inner<buffer) (hSpeed : 0≤speed) :
    0<nativeHoferChartStayRadius outer inner buffer speed ∧
    nativeHoferChartStayRadius outer inner buffer speed≤outer ∧
    inner+speed*nativeHoferChartStayRadius outer inner buffer speed<buffer := by
  let h := buffer-inner
  let t := h/(2*(1+speed))
  have hh : 0<h := sub_pos.mpr hGap
  have ht : 0<t := div_pos hh (by positivity)
  have he : (1+speed)*t=h/2 := by
    dsimp [t]
    have h₁ : 0<1+speed := by linarith only [hSpeed]
    field_simp [h₁.ne']
  have hmul : speed*min outer t≤h/2 :=
    (mul_le_mul_of_nonneg_left (min_le_right outer t) hSpeed).trans
      ((mul_le_mul_of_nonneg_right (by linarith : speed≤1+speed) ht.le).trans_eq he)
  exact ⟨lt_min hOuter ht,min_le_left _ _,by
    change inner+speed*min outer t<buffer
    dsimp [h] at hmul
    linarith only [hmul,hGap]⟩

theorem actual_native_hofer_true_closed_left_chart_stay
    (Q : OpenPartialHomeomorph W Y) (u : P→Y)
    (hU : ContinuousOn u {z : P|z.1≤0})
    (p : P) (hp : p.1=0) (outer inner buffer speed : ℝ)
    (hOuter : 0<outer) (hGap : inner<buffer) (hSpeed : 0≤speed)
    (hClosed : closedBall (0:W) buffer⊆Q.source)
    (hBase : u p∈Q.target) (hBaseNorm : ‖Q.symm (u p)‖≤ inner)
    (hConditional : ∀ z∈closedBall p outer,z.1≤0→u z∈Q.target→
      DifferentiableAt ℝ (Q.symm∘u) z ∧ ‖fderiv ℝ (Q.symm∘u) z‖≤speed) :
    let a := nativeHoferChartStayRadius outer inner buffer speed
    0<a ∧ a≤outer ∧ ∀ z∈closedBall p a,z.1≤0→
      u z∈Q.target ∧ ‖Q.symm (u z)‖≤ inner+speed*dist z p ∧ ‖Q.symm (u z)‖<buffer := by
  let a := nativeHoferChartStayRadius outer inner buffer speed
  obtain ⟨ha,hale,hMargin⟩ := native_hofer_chart_stay_radius_budget outer inner buffer speed hOuter hGap hSpeed
  refine ⟨ha,hale,?_⟩
  intro z hz hleft
  let ℓ : ℝ→P := fun t=>p+t • (z-p)
  let γ : ℝ→Y := u∘ℓ
  let D := fun t=>(fderiv ℝ (Q.symm∘u) (ℓ t)) (z-p)
  have hLine (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ℓ t∈closedBall p a ∧ (ℓ t).1≤0 := by
    have hsub : ℓ t-p=t • (z-p) := by dsimp [ℓ]; abel
    refine ⟨?_,?_⟩
    · rw [mem_closedBall,dist_eq_norm,hsub,norm_smul,Real.norm_of_nonneg ht.1]
      exact ((mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_eq (one_mul _)).trans
        (dist_eq_norm z p ▸ mem_closedBall.mp hz)
    · change p.1+t*(z.1-p.1)≤0
      rw [hp,sub_zero,zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos ht.1 hleft
  have hℓ : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ : ContinuousOn γ (Icc (0:ℝ) 1) :=
    hU.comp hℓ.continuousOn (fun t ht=>(hLine t ht).2)
  have hℓ₀ : ℓ 0=p := by simp [ℓ]
  have hℓ₁ : ℓ 1=z := by dsimp [ℓ]; rw [one_smul]; abel
  have hγ₀ : γ 0=u p := congrArg u hℓ₀
  have hLen : ‖z-p‖≤a := dist_eq_norm z p ▸ mem_closedBall.mp hz
  have hSize : inner+speed*‖z-p‖<buffer :=
    (add_le_add (le_refl inner) (mul_le_mul_of_nonneg_left hLen hSpeed)).trans_lt hMargin
  have hDif (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (hTrue : γ t∈Q.target) :
      HasDerivAt (Q.symm∘γ) (D t) t ∧ ‖D t‖≤speed*‖z-p‖ := by
    obtain ⟨hM,hBound⟩ := hConditional (ℓ t) (closedBall_subset_closedBall hale (hLine t ht).1)
      (hLine t ht).2 hTrue
    have hℓD : HasDerivAt ℓ (z-p) t := by
      simpa only [one_smul] using ((hasDerivAt_id' (x:=t)).smul_const (z-p)).const_add p
    refine ⟨hM.hasFDerivAt.comp_hasDerivAt t hℓD,?_⟩
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hBound (norm_nonneg _))
  have hStay := actual_native_hofer_closed_chart_buffer_no_first_exit Q γ D hγ inner (speed*‖z-p‖)
    buffer (mul_nonneg hSpeed (norm_nonneg _)) hSize hClosed (hγ₀.symm ▸ hBase)
      (hγ₀.symm ▸ hBaseNorm) hDif 1 ⟨zero_le_one,le_rfl⟩
  have hγ₁ : γ 1=u z := congrArg u hℓ₁
  rw [hγ₁,mul_one] at hStay
  rw [dist_eq_norm]
  exact ⟨hStay.1,hStay.2.1,hStay.2.1.trans_lt hSize⟩

#print axioms native_hofer_chart_stay_radius_budget
#print axioms actual_native_hofer_true_closed_left_chart_stay
end CannasHarness.Smooth.Ch11HoferNativeBoundary
