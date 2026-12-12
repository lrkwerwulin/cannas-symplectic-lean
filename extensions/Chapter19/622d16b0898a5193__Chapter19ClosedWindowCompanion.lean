import CannasHarness.Chapter19NativeEndpointRounding
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Variation.Ch19ClosedWindowCompanion
open Ch19EndpointCollarCutoff Ch19NativeEndpointRounding
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual convex interpolation; useful for keeping EVERY rounded path
inside the closed convex coordinate ball of a genuine atlas chart. -/
theorem blend_mem_convex (K : Set E) (hK : Convex ℝ K) (x y : E) (hx : x ∈ K) (hy : y ∈ K)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : x + θ • (y - x) ∈ K := by
  have h := hK hx hy (show 0 ≤ 1 - θ by linarith) hθ0 (show (1 - θ) + θ = 1 by ring)
  have heq : x + θ • (y - x) = (1 - θ) • x + θ • y := by module
  rw [heq]
  exact h

theorem rounded_mem_convex (K : Set E) (hK : Convex ℝ K) (γ η : ℝ → E) (c d ε t : ℝ)
    (hg : γ t ∈ K) (he : η t ∈ K) : rounded γ η c d ε t ∈ K :=
  blend_mem_convex K hK _ _ hg he _ (collarCutoff_bounds c d ε t).1 (collarCutoff_bounds c d ε t).2

def windowStep (u v t : ℝ) : ℝ := Real.smoothTransition ((t - u - (v - u) / 3) / ((v - u) / 3))

def leftCompanion (γ η : ℝ → E) (u v t : ℝ) : E := γ t + (1 - windowStep u v t) • (η t - γ t)
def rightCompanion (γ η : ℝ → E) (u v t : ℝ) : E := γ t + windowStep u v t • (η t - γ t)

theorem windowStep_smooth (u v : ℝ) : ContDiff ℝ ∞ (windowStep u v) :=
  Real.smoothTransition.contDiff.comp (((contDiff_id.sub contDiff_const).sub contDiff_const).div_const _)

theorem windowStep_bounds (u v t : ℝ) : 0 ≤ windowStep u v t ∧ windowStep u v t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem windowStep_zero (u v t : ℝ) (huv : u < v) (ht : t ≤ u + (v - u) / 3) : windowStep u v t = 0 := by
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem windowStep_one (u v t : ℝ) (huv : u < v) (ht : u + 2 * (v - u) / 3 ≤ t) : windowStep u v t = 1 := by
  exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by linarith : 0 < (v - u) / 3)).mpr (by linarith))

theorem leftCompanion_eq_eta (γ η : ℝ → E) (u v t : ℝ) (huv : u < v) (ht : t ≤ u + (v - u) / 3) :
    leftCompanion γ η u v t = η t := by
  rw [leftCompanion, windowStep_zero u v t huv ht, sub_zero, one_smul]
  abel

theorem leftCompanion_eq_gamma (γ η : ℝ → E) (u v t : ℝ) (huv : u < v) (ht : u + 2 * (v - u) / 3 ≤ t) :
    leftCompanion γ η u v t = γ t := by
  rw [leftCompanion, windowStep_one u v t huv ht, sub_self, zero_smul, add_zero]

theorem rightCompanion_eq_gamma (γ η : ℝ → E) (u v t : ℝ) (huv : u < v) (ht : t ≤ u + (v - u) / 3) :
    rightCompanion γ η u v t = γ t := by
  rw [rightCompanion, windowStep_zero u v t huv ht, zero_smul, add_zero]

theorem rightCompanion_eq_eta (γ η : ℝ → E) (u v t : ℝ) (huv : u < v) (ht : u + 2 * (v - u) / 3 ≤ t) :
    rightCompanion γ η u v t = η t := by
  rw [rightCompanion, windowStep_one u v t huv ht, one_smul]
  abel

theorem leftCompanion_smooth (γ η : ℝ → E) (u v : ℝ)
    (hg : ContDiffOn ℝ ∞ γ (Icc u v)) (he : ContDiffOn ℝ ∞ η (Icc u v)) :
    ContDiffOn ℝ ∞ (leftCompanion γ η u v) (Icc u v) :=
  hg.add ((contDiff_const.sub (windowStep_smooth u v)).contDiffOn.smul (he.sub hg))

theorem rightCompanion_smooth (γ η : ℝ → E) (u v : ℝ)
    (hg : ContDiffOn ℝ ∞ γ (Icc u v)) (he : ContDiffOn ℝ ∞ η (Icc u v)) :
    ContDiffOn ℝ ∞ (rightCompanion γ η u v) (Icc u v) :=
  hg.add ((windowStep_smooth u v).contDiffOn.smul (he.sub hg))

theorem leftCompanion_mem_convex (K : Set E) (hK : Convex ℝ K) (γ η : ℝ → E) (u v t : ℝ)
    (hg : γ t ∈ K) (he : η t ∈ K) : leftCompanion γ η u v t ∈ K :=
  blend_mem_convex K hK _ _ hg he _ (by linarith [(windowStep_bounds u v t).2]) (by linarith [(windowStep_bounds u v t).1])

theorem rightCompanion_mem_convex (K : Set E) (hK : Convex ℝ K) (γ η : ℝ → E) (u v t : ℝ)
    (hg : γ t ∈ K) (he : η t ∈ K) : rightCompanion γ η u v t ∈ K :=
  blend_mem_convex K hK _ _ hg he _ (windowStep_bounds u v t).1 (windowStep_bounds u v t).2

/-- Actual local endcap rounding that matches only the ORIGINAL left
endpoint value. The companion is deliberately returned to gamma at the
artificial other endpoint, so no artificial endpoint match is assumed. -/
def leftRounded (γ η : ℝ → E) (u v ε : ℝ) : ℝ → E := rounded γ (leftCompanion γ η u v) u v ε

def rightRounded (γ η : ℝ → E) (u v ε : ℝ) : ℝ → E := rounded γ (rightCompanion γ η u v) u v ε

theorem leftRounded_smooth (γ η : ℝ → E) (u v ε : ℝ) (hε : 0 < ε)
    (hg : ContDiffOn ℝ ∞ γ (Icc u v)) (he : ContDiffOn ℝ ∞ η (Icc u v)) :
    ContDiffOn ℝ ∞ (leftRounded γ η u v ε) (Icc u v) :=
  rounded_smoothOn_outer γ (leftCompanion γ η u v) u v u v ε hε hg (leftCompanion_smooth γ η u v hg he)

theorem rightRounded_smooth (γ η : ℝ → E) (u v ε : ℝ) (hε : 0 < ε)
    (hg : ContDiffOn ℝ ∞ γ (Icc u v)) (he : ContDiffOn ℝ ∞ η (Icc u v)) :
    ContDiffOn ℝ ∞ (rightRounded γ η u v ε) (Icc u v) :=
  rounded_smoothOn_outer γ (rightCompanion γ η u v) u v u v ε hε hg (rightCompanion_smooth γ η u v hg he)

theorem leftRounded_eq_eta (γ η : ℝ → E) (u v ε t : ℝ) (huv : u < v) (hε : 0 < ε)
    (hsmall : ε < (v - u) / 12) (hl : u + 2 * ε ≤ t) (hr : t ≤ u + (v - u) / 3) :
    leftRounded γ η u v ε t = η t := by
  rw [leftRounded, rounded_eq_competitor_middle γ (leftCompanion γ η u v) u v ε t hε hl (by linarith),
    leftCompanion_eq_eta γ η u v t huv hr]

theorem rightRounded_eq_eta (γ η : ℝ → E) (u v ε t : ℝ) (huv : u < v) (hε : 0 < ε)
    (hsmall : ε < (v - u) / 12) (hl : u + 2 * (v - u) / 3 ≤ t) (hr : t ≤ v - 2 * ε) :
    rightRounded γ η u v ε t = η t := by
  rw [rightRounded, rounded_eq_competitor_middle γ (rightCompanion γ η u v) u v ε t hε (by linarith) hr,
    rightCompanion_eq_eta γ η u v t huv hl]

theorem leftRounded_mem_convex (K : Set E) (hK : Convex ℝ K) (γ η : ℝ → E) (u v ε t : ℝ)
    (hg : γ t ∈ K) (he : η t ∈ K) : leftRounded γ η u v ε t ∈ K :=
  rounded_mem_convex K hK _ _ _ _ _ _ hg (leftCompanion_mem_convex K hK γ η u v t hg he)

theorem rightRounded_mem_convex (K : Set E) (hK : Convex ℝ K) (γ η : ℝ → E) (u v ε t : ℝ)
    (hg : γ t ∈ K) (he : η t ∈ K) : rightRounded γ η u v ε t ∈ K :=
  rounded_mem_convex K hK _ _ _ _ _ _ hg (rightCompanion_mem_convex K hK γ η u v t hg he)

theorem exists_leftRounded_phase_bound (γ η : ℝ → E) (u v : ℝ) (huv : u < v)
    (hg : ContDiffOn ℝ ∞ γ (Icc u v)) (he : ContDiffOn ℝ ∞ η (Icc u v)) (hu : η u = γ u) :
    ∃ V : ℝ, 0 < V ∧ ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc u v,
      ‖leftRounded γ η u v ε t‖ ≤ V ∧ ‖derivWithin (leftRounded γ η u v ε) (Icc u v) t‖ ≤ V := by
  apply exists_uniform_rounded_phase_bound γ (leftCompanion γ η u v) u v huv hg (leftCompanion_smooth γ η u v hg he)
  · rw [leftCompanion_eq_eta γ η u v u huv (by linarith)]
    exact hu
  · exact leftCompanion_eq_gamma γ η u v v huv (by linarith)

theorem exists_rightRounded_phase_bound (γ η : ℝ → E) (u v : ℝ) (huv : u < v)
    (hg : ContDiffOn ℝ ∞ γ (Icc u v)) (he : ContDiffOn ℝ ∞ η (Icc u v)) (hv : η v = γ v) :
    ∃ V : ℝ, 0 < V ∧ ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc u v,
      ‖rightRounded γ η u v ε t‖ ≤ V ∧ ‖derivWithin (rightRounded γ η u v ε) (Icc u v) t‖ ≤ V := by
  apply exists_uniform_rounded_phase_bound γ (rightCompanion γ η u v) u v huv hg (rightCompanion_smooth γ η u v hg he)
  · exact rightCompanion_eq_gamma γ η u v u huv (by linarith)
  · rw [rightCompanion_eq_eta γ η u v v huv (by linarith)]
    exact hv

#print axioms blend_mem_convex
#print axioms leftRounded_smooth
#print axioms rightRounded_smooth
#print axioms leftRounded_eq_eta
#print axioms rightRounded_eq_eta
#print axioms leftRounded_mem_convex
#print axioms rightRounded_mem_convex
#print axioms exists_leftRounded_phase_bound
#print axioms exists_rightRounded_phase_bound
end CannasHarness.Variation.Ch19ClosedWindowCompanion
