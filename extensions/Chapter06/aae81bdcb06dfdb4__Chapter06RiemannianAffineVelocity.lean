import CannasHarness.Chapter06RiemannianIntrinsicPathLength

/-! The actual manifold velocity under invertible affine time change.
Even at a nondifferentiable time, the definitions agree because both
native derivatives are zero there. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

def affineTime (k c : ℝ) (t : ℝ) : ℝ := k*t+c
def affineTimeInv (k c : ℝ) (t : ℝ) : ℝ := k⁻¹*(t-c)

theorem affineTime_left_inv {k : ℝ} (hk : k ≠ 0) (c : ℝ) :
    Function.LeftInverse (affineTimeInv k c) (affineTime k c) := by
  intro t
  simp [affineTime,affineTimeInv,← mul_assoc,inv_mul_cancel₀ hk]

theorem affineTime_right_inv {k : ℝ} (hk : k ≠ 0) (c : ℝ) :
    Function.RightInverse (affineTimeInv k c) (affineTime k c) := by
  intro t
  simp [affineTime,affineTimeInv,← mul_assoc,mul_inv_cancel₀ hk]

theorem affineTime_hasDerivAt (k c t : ℝ) : HasDerivAt (affineTime k c) k t := by
  unfold affineTime
  simpa only [id_eq,mul_one] using
    ((hasDerivAt_id t).const_mul k).add_const c

theorem affineTimeInv_hasDerivAt (k c t : ℝ) : HasDerivAt (affineTimeInv k c) k⁻¹ t := by
  unfold affineTimeInv
  simpa only [id_eq,mul_one] using
    ((hasDerivAt_id t).sub_const c).const_mul k⁻¹

theorem affineTime_smooth (k c : ℝ) : ContDiff ℝ ∞ (affineTime k c) := by
  unfold affineTime
  fun_prop

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

omit [IsManifold IE ∞ M] in
theorem affineTime_mdifferentiableAt_iff (γ : ℝ → M) {k : ℝ} (hk : k ≠ 0) (c t : ℝ) :
    MDifferentiableAt IR IE (γ ∘ affineTime k c) t ↔
      MDifferentiableAt IR IE γ (affineTime k c t) := by
  constructor
  · intro h
    have hI := (affineTimeInv_hasDerivAt k c (affineTime k c t)).differentiableAt.mdifferentiableAt
    have hh := h.comp_of_eq (affineTime k c t) hI (affineTime_left_inv hk c t)
    have he : (γ ∘ affineTime k c) ∘ affineTimeInv k c = γ := by
      funext s
      exact congrArg γ (affineTime_right_inv hk c s)
    rwa [he] at hh
  · intro h
    exact h.comp t (affineTime_hasDerivAt k c t).differentiableAt.mdifferentiableAt

omit [IsManifold IE ∞ M] in
theorem intrinsicVelocity_affineTime (γ : ℝ → M) {k : ℝ} (hk : k ≠ 0) (c t : ℝ) :
    mfderiv IR IE (γ ∘ affineTime k c) t (1:ℝ) =
      k • mfderiv IR IE γ (affineTime k c t) (1:ℝ) := by
  let s := affineTime k c t
  by_cases h : MDifferentiableAt IR IE γ s
  · have ha := affineTime_hasDerivAt k c t
    have hF := mfderiv_comp t h ha.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv,ha.hasFDerivAt.fderiv] at hF
    have hVal := congrArg (fun D : ℝ →L[ℝ] E => D (1:ℝ)) hF
    change mfderiv IR IE (γ ∘ affineTime k c) t (1:ℝ) =
      (show ℝ →L[ℝ] E from mfderiv IR IE γ s) ((1:ℝ) • k) at hVal
    rw [one_smul] at hVal
    rw [hVal]
    let D : ℝ →L[ℝ] E := mfderiv IR IE γ s
    change D k = k • D 1
    simpa only [smul_eq_mul,mul_one] using map_smul D k (1:ℝ)
  · have hn : ¬ MDifferentiableAt IR IE (γ ∘ affineTime k c) t :=
      (affineTime_mdifferentiableAt_iff γ hk c t).not.2 h
    rw [mfderiv_zero_of_not_mdifferentiableAt h,mfderiv_zero_of_not_mdifferentiableAt hn]
    change (0 : ℝ →L[ℝ] E) 1 = k • (0 : ℝ →L[ℝ] E) 1
    simp

/-- Exact metric speed law, including orientation reversal. -/
theorem intrinsicSpeed_affineTime (G : SmoothRiemannianMetric E M) (γ : ℝ → M)
    {k : ℝ} (hk : k ≠ 0) (c t : ℝ) :
    intrinsicSpeed G (γ ∘ affineTime k c) t =
      |k| * intrinsicSpeed G γ (affineTime k c t) := by
  let m := γ (affineTime k c t)
  let v := mfderiv IR IE γ (affineTime k c t) (1:ℝ)
  let g := (G.metric m).bilinear
  have hv : mfderiv IR IE (γ ∘ affineTime k c) t (1:ℝ) = k • v := intrinsicVelocity_affineTime γ hk c t
  change Real.sqrt (g (mfderiv IR IE (γ ∘ affineTime k c) t (1:ℝ))
    (mfderiv IR IE (γ ∘ affineTime k c) t (1:ℝ))) = |k| * Real.sqrt (g v v)
  have hE : g (k • v) (k • v) = k^2 * g v v := by
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    ring
  rw [hv,hE,Real.sqrt_mul (sq_nonneg k),Real.sqrt_sq_eq_abs]

#print axioms affineTime_mdifferentiableAt_iff
#print axioms intrinsicVelocity_affineTime
#print axioms intrinsicSpeed_affineTime
end CannasHarness.Smooth.Ch06RiemannianCoordinates
