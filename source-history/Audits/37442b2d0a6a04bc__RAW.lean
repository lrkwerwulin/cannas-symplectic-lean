import CannasHarness.Chapter23ActualCircleAdaptedLocalIFT

set_option autoImplicit false
set_option warningAsError true
set_option format.width 200
set_option maxHeartbeats 3300000
open Function Filter Set Topology
open scoped ContDiff

namespace CannasHarness.Ch23CircleAdaptedLocalIFTRAW
open Ch23CircleAdaptedLocalIFT

/-- Literal actual time, moment and section parameters in a true
partial chart, with no preexisting adapted chart. -/
theorem literal_four_coordinate_ift
    (flow : ℝ × (Fin 4 → ℝ) → (Fin 4 → ℝ)) (s : (Fin 2 → ℝ) → (Fin 4 → ℝ))
    (μ : (Fin 4 → ℝ) → ℝ) (e : (Fin 4 → ℝ) → (Fin 2 → ℝ))
    (p v u : Fin 4 → ℝ) (dm : (Fin 4 → ℝ) →L[ℝ] ℝ)
    (ds : (Fin 2 → ℝ) →L[ℝ] (Fin 4 → ℝ)) (de : (Fin 4 → ℝ) →L[ℝ] (Fin 2 → ℝ))
    (hs0 : s 0 = p) (hv : v ≠ 0) (hu : dm u = 1)
    (hf : ContDiffAt ℝ ∞ flow (0,p)) (hsc : ContDiffAt ℝ ∞ s 0)
    (hmc : ContDiffAt ℝ ∞ μ p) (hm : HasFDerivAt μ dm p) (hs : HasFDerivAt s ds 0)
    (hid : (fun x ↦ flow (0,x)) =ᶠ[𝓝 p] fun x ↦ x)
    (ht : HasFDerivAt (fun t ↦ flow (t,p)) ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 0)
    (hms : (fun y ↦ μ (s y)) =ᶠ[𝓝 (0 : Fin 2 → ℝ)] fun _ ↦ 0)
    (hμf : (fun z : ℝ × (Fin 4 → ℝ) ↦ μ (flow z)) =ᶠ[𝓝 (0,p)] fun z ↦ μ z.2)
    (he : HasFDerivAt e de p)
    (hes : (fun y ↦ e (s y)) =ᶠ[𝓝 (0 : Fin 2 → ℝ)] fun y ↦ y)
    (het : (fun t ↦ e (flow (t,p))) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ e p) :
    ∃ c : OpenPartialHomeomorph (Fin 4 → ℝ) (ℝ × (ℝ × (Fin 2 → ℝ))),
      p ∈ c.source ∧ c p = 0 ∧ ContDiffAt ℝ ∞ c p ∧ ContDiffAt ℝ ∞ c.symm 0 ∧
      (∀ x ∈ c.source, (c x).2.1 = μ x) ∧
      ((fun z : ℝ × (ℝ × (Fin 2 → ℝ)) ↦ c (flow (z.1,s z.2.2 + z.2.1 • u))) =ᶠ[𝓝 0]
        fun z ↦ (z.1,(μ (flow (z.1,s z.2.2 + z.2.1 • u)),z.2.2))) ∧
      ((fun z : ℝ × (Fin 2 → ℝ) ↦ c.symm (z.1,(0,z.2))) =ᶠ[𝓝 0]
        fun z ↦ flow (z.1,s z.2)) ∧
      ((fun t : ℝ ↦ c (flow (t,p))) =ᶠ[𝓝 0] fun t ↦ (t,(0,0))) := by
  obtain ⟨h⟩ := exists_adapted_local_chart flow s μ e p v u dm ds hs0 hv hu hf hsc hmc
    hm hs hid ht hms hμf he hes het
  exact ⟨h.c,h.mem_center,h.center,h.smooth_here,h.smooth_inverse_here,h.moment_here,
    h.exact_sweep,h.genuine_zero_inverse,(actual_theta_is_orbit_axis flow s μ p u h hs0).1⟩

#print axioms literal_four_coordinate_ift
end CannasHarness.Ch23CircleAdaptedLocalIFTRAW
