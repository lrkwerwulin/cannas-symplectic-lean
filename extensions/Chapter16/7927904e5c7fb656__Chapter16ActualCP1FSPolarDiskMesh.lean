import CannasHarness.Chapter16ActualCP1FSPolarDensity
import CannasHarness.Chapter11ActualFiniteMeshParameterFTC

/-! Signed polar sample sums for the actual affine FS form, with the
true derivative of the anchored radial primitive. This is a finite-mesh
limit, not a second definition of total area or a Lebesgue integral. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000
noncomputable section

open Set Filter Function
open scoped Topology BigOperators
namespace CannasHarness.Ch16HW12Log

open Smooth.Ch11ActualRadialMesh

def hw12CP1PolarRadialPrimitive (r : ℝ) : ℝ :=
  (1/2 : ℝ) + (-1/2 : ℝ) * (r^2 + 1)⁻¹

theorem hw12CP1PolarRadialPrimitive_zero : hw12CP1PolarRadialPrimitive 0 = 0 := by
  norm_num [hw12CP1PolarRadialPrimitive]

theorem hw12CP1PolarRadialPrimitive_hasDerivAt (r : ℝ) :
    HasDerivAt hw12CP1PolarRadialPrimitive (hw12CP1PolarRadialDensity r) r := by
  have h : HasDerivAt (fun x : ℝ => x^2+1) (2*r) r := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hasDerivAt_pow 2 r).add_const (1 : ℝ)
  have hn : r^2 + 1 ≠ 0 := by positivity
  have hv : (-1/2 : ℝ) * (-(2*r) / (r^2+1)^2) = hw12CP1PolarRadialDensity r := by
    unfold hw12CP1PolarRadialDensity
    simp only [div_eq_mul_inv]
    ring
  rw [← hv]
  exact ((h.inv hn).const_mul (-1/2 : ℝ)).const_add (1/2 : ℝ)

theorem hw12CP1PolarRadialDensity_continuous : Continuous hw12CP1PolarRadialDensity := by
  have hc : Continuous (fun x : ℝ => ((x^2 + 1)^2 : ℝ)) :=
    ((continuous_id.pow 2).add continuous_const).pow 2
  exact continuous_id.div hc (fun _ => by positivity)

theorem hw12CP1PolarRadialMesh_uniform {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n : ℕ => fun R : ℝ => meshAverage
        (fun s => R * hw12CP1PolarRadialDensity (R*s)) (n+1))
      (fun R : ℝ => hw12CP1PolarRadialPrimitive R - hw12CP1PolarRadialPrimitive 0) atTop K := by
  let F : ℝ × ℝ → ℝ := fun p => hw12CP1PolarRadialPrimitive (p.1*p.2)
  let D : ℝ × ℝ → ℝ := fun p => p.1 * hw12CP1PolarRadialDensity (p.1*p.2)
  have hD : Continuous D :=
    continuous_fst.mul (hw12CP1PolarRadialDensity_continuous.comp (continuous_fst.mul continuous_snd))
  have hf : ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun y => F (x,y)) (D (x,t)) t := by
    intro x _ t _
    have hx : HasDerivAt (fun y : ℝ => x*y) x t := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul x
    have h := (hw12CP1PolarRadialPrimitive_hasDerivAt (x*t)).comp t hx
    change HasDerivAt (fun y : ℝ => hw12CP1PolarRadialPrimitive (x*y))
      (hw12CP1PolarRadialDensity (x*t) * x) t at h
    change HasDerivAt (fun y : ℝ => hw12CP1PolarRadialPrimitive (x*y))
      (x * hw12CP1PolarRadialDensity (x*t)) t
    rw [mul_comm x (hw12CP1PolarRadialDensity (x*t))]
    exact h
  simpa only [D, F, mul_one, mul_zero] using
    actual_equal_mesh_uniform_on_compact_parameters hK hD.continuousOn hf

/-- The literal left samples of a signed polar two-form on
[0,R]×[-π,π], in the orientation dr then dθ. -/
def hw12CP1SignedPolarRectangleMesh (a : ℝ × ℝ → ℝ) (R : ℝ) (N : ℕ) : ℝ :=
  (R * meshWidth N) * (2 * Real.pi * meshWidth N) *
   ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
     a (R * meshPoint N k, -Real.pi + (2 * Real.pi) * meshPoint N j)

theorem hw12CP1AmbientPolarRectangleMesh_factor (R : ℝ) {N : ℕ} (hN : 0 < N) :
    hw12CP1SignedPolarRectangleMesh hw12CP1AmbientSignedPolarDensity R N =
      (2 * Real.pi) * meshAverage (fun s => R * hw12CP1PolarRadialDensity (R*s)) N := by
  simp only [hw12CP1SignedPolarRectangleMesh, hw12CP1AmbientSignedPolarDensity_eq, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, meshAverage, smul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [meshWidth, one_div]
  field_simp [hn]

theorem hw12CP1PolarRadialPrimitive_endpoint (R : ℝ) :
    (2 * Real.pi) * (hw12CP1PolarRadialPrimitive R - hw12CP1PolarRadialPrimitive 0) =
      Real.pi * R^2 / (R^2+1) := by
  rw [hw12CP1PolarRadialPrimitive_zero, sub_zero, hw12CP1PolarRadialPrimitive]
  have hn : R^2 + 1 ≠ 0 := by positivity
  field_simp [hn]
  ring

theorem hw12CP1AmbientSignedPolarRectangleMesh_tendsto (R : ℝ) :
    Tendsto (fun n : ℕ => hw12CP1SignedPolarRectangleMesh hw12CP1AmbientSignedPolarDensity R (n+1))
      atTop (𝓝 (Real.pi * R^2 / (R^2+1))) := by
  have hK : IsCompact ({R} : Set ℝ) := isCompact_singleton
  have h := (hw12CP1PolarRadialMesh_uniform hK).tendsto_at (x := R) (mem_singleton R)
  have hT := h.const_mul (2 * Real.pi)
  rw [hw12CP1PolarRadialPrimitive_endpoint R] at hT
  exact hT.congr' (Filter.Eventually.of_forall
    (fun n => (hw12CP1AmbientPolarRectangleMesh_factor R (Nat.succ_pos n)).symm))

theorem hw12CP1PolarMeshValues_tendsto_pi :
    Tendsto (fun R : ℝ => Real.pi * R^2 / (R^2+1)) atTop (𝓝 Real.pi) := by
  have hG : Tendsto (fun R : ℝ => R^2+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
  have hI : Tendsto (fun R : ℝ => (R^2+1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp hG
  have h1 : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have he : (fun R : ℝ => Real.pi * R^2 / (R^2+1)) =
      fun R => Real.pi * (1 - (R^2+1)⁻¹) := by
    funext R
    have hn : R^2+1 ≠ 0 := by positivity
    field_simp [hn]
    ring
  rw [he]
  simpa only [sub_zero, mul_one] using (h1.sub hI).const_mul Real.pi

#print axioms hw12CP1PolarRadialPrimitive_hasDerivAt
#print axioms hw12CP1PolarRadialDensity_continuous
#print axioms hw12CP1PolarRadialMesh_uniform
#print axioms hw12CP1AmbientPolarRectangleMesh_factor
#print axioms hw12CP1PolarRadialPrimitive_endpoint
#print axioms hw12CP1AmbientSignedPolarRectangleMesh_tendsto
#print axioms hw12CP1PolarMeshValues_tendsto_pi

end CannasHarness.Ch16HW12Log
