import CannasHarness.Chapter18PendulumCriticalAndWidth
import CannasHarness.Chapter18SmoothHamiltonianSection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime

/-! HW13 normalized simple pendulum: true all-initial complete native ODE.
Global1-Lipschitz is proved. A state-dependent ball gives the SAME
Picard time1/4 at every initial point; the native uniform-time theorem
then yields actual global curves and actual global uniqueness. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold NNReal
namespace CannasHarness.Smooth.Ch18PendulumComplete
open Ch18OscillatorComplete Ch18PendulumPhase

def field (x : Plane) : Plane := (x.2,-Real.sin x.1)

theorem field_eq_hamiltonian (x : Plane) :
    field x = hamiltonianVector planeSymplectic energy x :=
  (hamiltonianVector_eq x).symm

theorem field_globally_one_lipschitz : LipschitzWith 1 field := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change max |x.2-y.2| |(-Real.sin x.1)-(-Real.sin y.1)| ≤
    (1:ℝ) * max |x.1-y.1| |x.2-y.2|
  rw [one_mul]
  apply max_le
  · exact le_max_right _ _
  · rw [show (-Real.sin x.1)-(-Real.sin y.1) = -(Real.sin x.1-Real.sin y.1) by ring,
      abs_neg]
    exact (Real.abs_sin_sub_sin_le x.1 y.1).trans (le_max_left _ _)

theorem field_norm_on_state_ball (x y : Plane)
    (hy : y ∈ closedBall x (1+‖x‖)) :
    ‖field y‖ ≤ 2*(1+‖x‖) := by
  have hd : ‖y-x‖ ≤ 1+‖x‖ := by simpa only [mem_closedBall,dist_eq_norm] using hy
  have hn : ‖y‖ ≤ (1+‖x‖)+‖x‖ :=
    (norm_le_norm_sub_add y x).trans (by linarith)
  change max |y.2| |-Real.sin y.1| ≤ 2*(1+‖x‖)
  rw [abs_neg]
  apply max_le
  · have hp : |y.2| ≤ ‖y‖ := norm_snd_le y
    linarith [norm_nonneg x]
  · have hs := Real.abs_sin_le_one y.1
    linarith [norm_nonneg x]

/-- A fixed time valid for ALL initial values, from actual native Picard data;
the state radius varies but the time does not. -/
theorem exists_uniform_quarter_time (x : Plane) :
    ∃ γ : ℝ → Plane,γ 0=x ∧
      IsMIntegralCurveOn (I := 𝓘(ℝ,Plane)) γ (hamiltonianVector planeSymplectic energy)
        (Ioo (-(1/4:ℝ)) (1/4:ℝ)) := by
  let A : ℝ≥0 := ⟨1+‖x‖,by positivity⟩
  let t0 : Icc (-(1/4:ℝ)) (1/4:ℝ) := ⟨0,by norm_num⟩
  have hP : IsPicardLindelof (fun _ : ℝ => field) t0 x A 0 (2*A) 1 := by
    refine ⟨fun _ _ => field_globally_one_lipschitz.lipschitzOnWith,
      fun _ _ => continuous_const.continuousOn,?_,?_⟩
    · intro t ht y hy
      exact field_norm_on_state_ball x y hy
    · norm_num [t0]
      have hA : 0 ≤ (A : ℝ) := A.property
      nlinarith
  obtain ⟨γ,hγ0,hγ⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨γ,hγ0,?_⟩
  intro t ht
  have hclosed : t ∈ Icc (-(1/4:ℝ)) (1/4:ℝ) := ⟨ht.1.le,ht.2.le⟩
  have hAt : HasDerivAt γ (field (γ t)) t :=
    (hγ t hclosed).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hM := hAt.hasFDerivAt.hasMFDerivAt
  rw [← field_eq_hamiltonian]
  exact hM.hasMFDerivWithinAt

theorem native_hamiltonian_section_C1 :
    ContMDiff 𝓘(ℝ,Plane) (𝓘(ℝ,Plane).tangent) 1
      (fun x => (⟨x,hamiltonianVector planeSymplectic energy x⟩ :
        TangentBundle 𝓘(ℝ,Plane) Plane)) :=
  (Ch18SmoothHamiltonianSection.hamiltonianVector_section_smooth
    planeSymplectic energy energy_smooth).of_le (by simp)

/-- Actual all-time existence through EVERY initial coordinate point. -/
theorem exists_global_hamiltonian_curve (x : Plane) :
    ∃ γ : ℝ → Plane,γ 0=x ∧
      IsMIntegralCurve (I := 𝓘(ℝ,Plane)) γ (hamiltonianVector planeSymplectic energy) :=
  exists_isMIntegralCurve_of_isMIntegralCurveOn native_hamiltonian_section_C1
    (by norm_num : (0:ℝ)<1/4) exists_uniform_quarter_time x

theorem existsUnique_global_hamiltonian_curve (x : Plane) :
    ∃! γ : ℝ → Plane,γ 0=x ∧
      IsMIntegralCurve (I := 𝓘(ℝ,Plane)) γ (hamiltonianVector planeSymplectic energy) := by
  obtain ⟨γ,hγ0,hγ⟩ := exists_global_hamiltonian_curve x
  refine ⟨γ,⟨hγ0,hγ⟩,?_⟩
  intro β hβ
  exact isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless native_hamiltonian_section_C1
    hβ.2 hγ (hβ.1.trans hγ0.symm)

/-- The same complete native ODE through any prescribed point at any
prescribed real initial time. -/
theorem exists_global_hamiltonian_curve_at_time (t0 : ℝ) (x : Plane) :
    ∃ γ : ℝ → Plane,γ t0=x ∧
      IsMIntegralCurve (I := 𝓘(ℝ,Plane)) γ (hamiltonianVector planeSymplectic energy) := by
  obtain ⟨γ,hγ0,hγ⟩ := exists_global_hamiltonian_curve x
  refine ⟨fun t => γ (t-t0),?_,?_⟩
  · simpa only [sub_self] using hγ0
  · simpa only [sub_eq_add_neg,Function.comp_def] using hγ.comp_add (-t0)

/-- Fully expanded classical Hamilton equations on the actual all-time
native curve, with every initial coordinate point realized. -/
theorem exists_complete_classical_hamilton_equations (x : Plane) :
    ∃ γ : ℝ → Plane,γ 0=x ∧
      ∀ t : ℝ,HasDerivAt γ ((γ t).2,-Real.sin (γ t).1) t := by
  obtain ⟨γ,hγ0,hγ⟩ := exists_global_hamiltonian_curve x
  refine ⟨γ,hγ0,?_⟩
  intro t
  have hd := (hγ t).hasFDerivAt.hasDerivAt
  have he : ((1 : ℝ →L[ℝ] ℝ).smulRight
      (hamiltonianVector planeSymplectic energy (γ t))) 1 =
        ((γ t).2,-Real.sin (γ t).1) := by
    change (1:ℝ) • hamiltonianVector planeSymplectic energy (γ t) = _
    rw [one_smul,hamiltonianVector_eq]
  exact he ▸ hd

#print axioms exists_global_hamiltonian_curve_at_time
#print axioms exists_complete_classical_hamilton_equations

#print axioms field_globally_one_lipschitz
#print axioms field_norm_on_state_ball
#print axioms exists_uniform_quarter_time
#print axioms native_hamiltonian_section_C1
#print axioms exists_global_hamiltonian_curve
#print axioms existsUnique_global_hamiltonian_curve
end CannasHarness.Smooth.Ch18PendulumComplete
