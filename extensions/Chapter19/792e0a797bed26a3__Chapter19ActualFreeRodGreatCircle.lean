import CannasHarness.Chapter19ActualFreeRodReaction
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The true supplied free-rod axis has constant physical speed. A
nonzero-speed axis lies in its own initial 2-plane by a positive
projected energy argument, not by a chosen ambient Kepler rotation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

noncomputable section
open Set Function Filter
open scoped BigOperators InnerProductSpace Topology
namespace CannasHarness.Chapter19ActualFreeRodGreatCircle
open Chapter19ActualTwoMassRigidRod Chapter19ActualFreeRodReaction

private def coord (i : Fin 3) : Position →L[ℝ] ℝ :=
  PiLp.proj (p := (2:ENNReal)) (β := fun _ : Fin 3 ↦ ℝ) i

private theorem native_normSq_hasDerivAt {f : ℝ → Position} {v : Position} {t : ℝ}
    (h : HasDerivAt f v t) : HasDerivAt (fun u ↦ ‖f u‖^2) (2*⟪f t,v⟫_ℝ) t := by
  have hf (i : Fin 3) : HasDerivAt (fun u ↦ f u i) (v i) t :=
    (coord i).hasFDerivAt.comp_hasDerivAt t h
  have hs (i : Fin 3) : HasDerivAt (fun u ↦ (f u i)^2) (2*(f t i*v i)) t := by
    rw [show (fun u ↦ (f u i)^2) = (fun u ↦ f u i*f u i) from funext (fun _ ↦ pow_two _)]
    exact ((hf i).fun_mul (hf i)).congr_deriv (by ring)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hs i)
  have he : (fun u ↦ ∑ i : Fin 3, (f u i)^2) = (fun u ↦ ‖f u‖^2) := by
    funext u
    exact (EuclideanSpace.real_norm_sq_eq _).symm
  rw [he] at hsum
  simpa only [PiLp.inner_apply,Real.inner_apply,Finset.mul_sum] using hsum

private theorem actual_axis_orthogonal_velocity {m₁ m₂ ℓ : ℝ} {s : Set ℝ}
    {q v : ℝ → Pair} {τ : ℝ → ℝ} (h : IsFreeAxialRodOn m₁ m₂ ℓ s q v τ)
    (hs : IsOpen s) {t : ℝ} (ht : t ∈ s) :
    ⟪axisVelocity (q t),axisVelocity (v t)⟫_ℝ = 0 := by
  have he : ∀ᶠ u in 𝓝 t, u ∈ s := hs.mem_nhds ht
  exact actual_fixed_rod_axis_tangent (h.position_velocity t ht)
    (he.mono (fun u hu ↦ h.fixed_length u hu))

theorem actual_axis_speed_sq_hasDerivAt_zero {m₁ m₂ ℓ : ℝ} {s : Set ℝ}
    {q v : ℝ → Pair} {τ : ℝ → ℝ} (h : IsFreeAxialRodOn m₁ m₂ ℓ s q v τ)
    (hs : IsOpen s) {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun u ↦ ‖axisVelocity (v u)‖^2) 0 t := by
  have hd := supplied_rod_axis_velocity_hasDerivAt h ht
  have hp : ⟪axisVelocity (v t),axisVelocity (q t)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact actual_axis_orthogonal_velocity h hs ht
  exact (native_normSq_hasDerivAt hd).congr_deriv (by
    rw [real_inner_smul_right,hp,mul_zero,mul_zero])

/-- The true original axis speed is constant, including the case
in which the original axis velocity is identically zero. -/
theorem actual_axis_speed_constant {m₁ m₂ ℓ : ℝ} {s : Set ℝ}
    {q v : ℝ → Pair} {τ : ℝ → ℝ} (h : IsFreeAxialRodOn m₁ m₂ ℓ s q v τ)
    (hs : IsOpen s) (hc : IsPreconnected s) {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    ‖axisVelocity (v t)‖ = ‖axisVelocity (v t₀)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact hs.is_const_of_deriv_eq_zero hc
    (fun _ hu ↦ (actual_axis_speed_sq_hasDerivAt_zero h hs hu).differentiableAt.differentiableWithinAt)
    (fun _ hu ↦ (actual_axis_speed_sq_hasDerivAt_zero h hs hu).deriv) ht ht₀

/-- At zero initial relative speed, the actual axis is stationary on
the entire supplied connected time set. The center need not be resting. -/
theorem actual_zero_speed_axis_stationary {m₁ m₂ ℓ : ℝ} {s : Set ℝ}
    {q v : ℝ → Pair} {τ : ℝ → ℝ} (h : IsFreeAxialRodOn m₁ m₂ ℓ s q v τ)
    (hs : IsOpen s) (hc : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hzero : axisVelocity (v t₀) = 0) :
    ∀ t ∈ s, axisVelocity (v t) = 0 ∧ axisVelocity (q t) = axisVelocity (q t₀) := by
  have hZ (u : ℝ) (hu : u ∈ s) : axisVelocity (v u) = 0 := by
    apply norm_eq_zero.mp
    rw [actual_axis_speed_constant h hs hc hu ht₀,hzero,norm_zero]
  intro t ht
  refine ⟨hZ t ht,?_⟩
  exact hs.is_const_of_deriv_eq_zero hc
    (fun _ hu ↦ (supplied_rod_axis_hasDerivAt h hu).differentiableAt.differentiableWithinAt)
    (fun _ hu ↦ (supplied_rod_axis_hasDerivAt h hu).deriv.trans (hZ _ hu)) ht ht₀

private def dotMap (d : Position) : Position →L[ℝ] ℝ :=
  ∑ i : Fin 3, (d i) • coord i

private theorem dotMap_eq_inner (d x : Position) : dotMap d x = ⟪d,x⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp [dotMap,coord,mul_comm]

private def spanMap (d u : Position) : (ℝ×ℝ) →L[ℝ] Position :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight d +
  (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight u

private theorem spanMap_formula (d u : Position) (a : ℝ×ℝ) :
    spanMap d u a = a.1 • d + a.2 • u := rfl

/-- The actual plane spanned by the actual initial axis and tangent
vectors, given as their native real two-coordinate image. -/
def initialAxisPlane (d u : Position) : Submodule ℝ Position :=
  (spanMap d u).toLinearMap.range

theorem initialAxisPlane_finrank_two {d u : Position} (hd : d ≠ 0) (hu : u ≠ 0)
    (hortho : ⟪d,u⟫_ℝ = 0) : Module.finrank ℝ (initialAxisPlane d u) = 2 := by
  have horth' : ⟪u,d⟫_ℝ = 0 := by rwa [real_inner_comm]
  have hD (a : ℝ×ℝ) : ⟪d,spanMap d u a⟫_ℝ = a.1*‖d‖^2 := by
    rw [spanMap_formula,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hortho,mul_zero,add_zero]
  have hU (a : ℝ×ℝ) : ⟪u,spanMap d u a⟫_ℝ = a.2*‖u‖^2 := by
    rw [spanMap_formula,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,horth',mul_zero,zero_add]
  have hi : Injective (spanMap d u).toLinearMap := by
    intro a b hab
    change spanMap d u a = spanMap d u b at hab
    apply Prod.ext
    · apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd))
      rw [← hD,← hD,hab]
    · apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))
      rw [← hU,← hU,hab]
  have hh := LinearMap.finrank_range_of_inj hi
  rw [Module.finrank_prod,Module.finrank_self] at hh
  exact hh

private def planeResidual (d u : Position) : Position →L[ℝ] Position :=
  ContinuousLinearMap.id ℝ Position -
    ((‖d‖^2)⁻¹ • dotMap d).smulRight d -
    ((‖u‖^2)⁻¹ • dotMap u).smulRight u

private theorem planeResidual_formula (d u x : Position) :
    planeResidual d u x =
      x-((‖d‖^2)⁻¹*⟪d,x⟫_ℝ) • d-((‖u‖^2)⁻¹*⟪u,x⟫_ℝ) • u := by
  simp [planeResidual,dotMap_eq_inner,smul_eq_mul]

private theorem residual_initial_axis {d u : Position} (hd : d ≠ 0) (hdu : ⟪d,u⟫_ℝ = 0) :
    planeResidual d u d = 0 := by
  have hu : ⟪u,d⟫_ℝ=0 := by rwa [real_inner_comm]
  rw [planeResidual_formula,real_inner_self_eq_norm_sq,hu,mul_zero,zero_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)),one_smul,sub_self,sub_zero]

private theorem residual_initial_velocity {d u : Position} (hu : u ≠ 0) (hdu : ⟪d,u⟫_ℝ = 0) :
    planeResidual d u u = 0 := by
  rw [planeResidual_formula,real_inner_self_eq_norm_sq,hdu,mul_zero,zero_smul,sub_zero,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)),one_smul,sub_self]

private theorem in_initial_plane_of_residual_zero {d u x : Position}
    (hx : planeResidual d u x = 0) : x ∈ initialAxisPlane d u := by
  refine ⟨((‖d‖^2)⁻¹*⟪d,x⟫_ℝ,(‖u‖^2)⁻¹*⟪u,x⟫_ℝ),?_⟩
  change spanMap d u _ = x
  rw [spanMap_formula]
  rw [planeResidual_formula] at hx
  simpa only [add_comm] using (sub_eq_iff_eq_add.mp (sub_eq_zero.mp hx)).symm

private theorem axis_velocity_linearized {m₁ m₂ ℓ : ℝ} {s : Set ℝ}
    {q v : ℝ → Pair} {τ : ℝ → ℝ} (h : IsFreeAxialRodOn m₁ m₂ ℓ s q v τ)
    (hs : IsOpen s) (hc : IsPreconnected s) {t t₀ : ℝ} (ht : t ∈ s) (ht₀ : t₀ ∈ s) :
    HasDerivAt (fun z ↦ axisVelocity (v z))
      ((-(‖axisVelocity (v t₀)‖^2/ℓ^2)) • axisVelocity (q t)) t := by
  have H := (actual_axis_spherical_geodesic_equation h hs ht).congr_of_eventuallyEq
    (show (fun z ↦ axisVelocity (v z)) =ᶠ[𝓝 t] (fun z ↦ deriv (fun z' ↦ axisVelocity (q z')) z) from by
      filter_upwards [hs.mem_nhds ht] with u hu
      exact (supplied_rod_axis_hasDerivAt h hu).deriv.symm)
  rwa [actual_axis_speed_constant h hs hc ht ht₀] at H

/-- On a nonzero-speed supplied trajectory, the true original axis
always lies in the plane chosen by its own original axis and tangent. -/
theorem actual_axis_remains_in_initial_plane {m₁ m₂ ℓ : ℝ} {s : Set ℝ}
    {q v : ℝ → Pair} {τ : ℝ → ℝ} (h : IsFreeAxialRodOn m₁ m₂ ℓ s q v τ)
    (hs : IsOpen s) (hc : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hu : axisVelocity (v t₀) ≠ 0) :
    MapsTo (fun t ↦ axisVelocity (q t)) s
      (initialAxisPlane (axisVelocity (q t₀)) (axisVelocity (v t₀))) := by
  let d := fun u ↦ axisVelocity (q u)
  let vax := fun u ↦ axisVelocity (v u)
  let B := planeResidual (d t₀) (vax t₀)
  let c := ‖vax t₀‖^2/ℓ^2
  have hℓ : ‖d t₀‖ = ℓ := h.fixed_length t₀ ht₀
  have hd₀ : d t₀ ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hℓ]
    exact h.length_pos.ne'
  have hdu := actual_axis_orthogonal_velocity h hs ht₀
  have hcpos : 0 < c := div_pos (pow_pos (norm_pos_iff.mpr hu) 2) (pow_pos h.length_pos 2)
  let energy := fun u ↦ ‖B (vax u)‖^2 + c*‖B (d u)‖^2
  have he (u : ℝ) (hu' : u ∈ s) : HasDerivAt energy 0 u := by
    have hD : HasDerivAt (fun u ↦ B (d u)) (B (vax u)) u :=
      B.hasFDerivAt.comp_hasDerivAt u (supplied_rod_axis_hasDerivAt h hu')
    have hU : HasDerivAt (fun u ↦ B (vax u)) ((-c) • B (d u)) u := by
      have H := B.hasFDerivAt.comp_hasDerivAt u (axis_velocity_linearized h hs hc hu' ht₀)
      exact H.congr_deriv (map_smul B (-c) (d u))
    have H := (native_normSq_hasDerivAt hU).add ((native_normSq_hasDerivAt hD).const_mul c)
    apply H.congr_deriv
    rw [real_inner_smul_right,real_inner_comm (B (d u)) (B (vax u))]
    ring
  have he₀ : energy t₀ = 0 := by
    change ‖planeResidual (d t₀) (vax t₀) (vax t₀)‖^2 +
      c*‖planeResidual (d t₀) (vax t₀) (d t₀)‖^2 = 0
    rw [residual_initial_velocity hu hdu,residual_initial_axis hd₀ hdu,norm_zero]
    norm_num
  intro t ht
  have hf := hs.is_const_of_deriv_eq_zero hc
    (fun _ hu' ↦ (he _ hu').differentiableAt.differentiableWithinAt)
    (fun _ hu' ↦ (he _ hu').deriv) ht ht₀
  have hzero : energy t = 0 := hf.trans he₀
  change ‖B (vax t)‖^2+c*‖B (d t)‖^2 = 0 at hzero
  have hprod := (add_eq_zero_iff_of_nonneg (sq_nonneg ‖B (vax t)‖)
    (mul_nonneg hcpos.le (sq_nonneg ‖B (d t)‖))).mp hzero
  have hx : B (d t) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp hprod.2).resolve_left hcpos.ne'))
  exact in_initial_plane_of_residual_zero hx

/-- Nonzero-speed rod: the literal physical axis is in a native great
circle of radius ℓ, and its normalized oriented axis is in the unit
great circle of the very same chosen initial plane. -/
theorem actual_nonzero_rod_axis_great_circles {m₁ m₂ ℓ : ℝ} {s : Set ℝ}
    {q v : ℝ → Pair} {τ : ℝ → ℝ} (h : IsFreeAxialRodOn m₁ m₂ ℓ s q v τ)
    (hs : IsOpen s) (hc : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hu : axisVelocity (v t₀) ≠ 0) :
    let P := initialAxisPlane (axisVelocity (q t₀)) (axisVelocity (v t₀))
    Module.finrank ℝ P = 2 ∧
      MapsTo (fun t ↦ axisVelocity (q t)) s ((P : Set Position) ∩ rodAxes ℓ) ∧
      MapsTo (fun t ↦ ℓ⁻¹ • axisVelocity (q t)) s ((P : Set Position) ∩ rodAxes 1) := by
  let P := initialAxisPlane (axisVelocity (q t₀)) (axisVelocity (v t₀))
  have hd : axisVelocity (q t₀) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [show ‖axisVelocity (q t₀)‖ = ℓ from h.fixed_length t₀ ht₀]
    exact h.length_pos.ne'
  have hP : MapsTo (fun t ↦ axisVelocity (q t)) s P :=
    actual_axis_remains_in_initial_plane h hs hc ht₀ hu
  refine ⟨initialAxisPlane_finrank_two hd hu (actual_axis_orthogonal_velocity h hs ht₀),?_,?_⟩
  · intro t ht
    exact ⟨hP ht,(rodAxes_iff ℓ _).2 (h.fixed_length t ht)⟩
  · intro t ht
    refine ⟨P.smul_mem _ (hP ht),(rodAxes_iff 1 _).2 ?_⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h.length_pos),
      show ‖axisVelocity (q t)‖ = ℓ from h.fixed_length t ht,inv_mul_cancel₀ h.length_pos.ne']

#print axioms actual_axis_speed_sq_hasDerivAt_zero
#print axioms actual_axis_speed_constant
#print axioms actual_zero_speed_axis_stationary
#print axioms initialAxisPlane_finrank_two
#print axioms actual_axis_remains_in_initial_plane
#print axioms actual_nonzero_rod_axis_great_circles
end CannasHarness.Chapter19ActualFreeRodGreatCircle
