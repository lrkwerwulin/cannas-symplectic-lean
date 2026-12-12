import CannasHarness.Chapter18PendulumInstability
import CannasHarness.Chapter18FirstIntegralComplete
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IntermediateValue

/-! HW13(c), native coordinate-plane Lyapunov stability.
Energy conservation is the genuine original18.9 theorem, not a premise.
A true compact-sphere positive-energy barrier and the intermediate value
theorem prevent escape. No all-initial complete flow or global T*S¹
identification is claimed. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18PendulumStability
open Ch18OscillatorComplete Ch18PendulumPhase Ch18PendulumInstability

theorem energy_nonneg (p : Plane) : 0 ≤ energy p := by
  have hc := Real.cos_le_one p.1
  unfold energy
  nlinarith [sq_nonneg p.2]

theorem energy_zero_iff (p : Plane) :
    energy p = 0 ↔ p.2 = 0 ∧ Real.cos p.1 = 1 := by
  constructor
  · intro h
    have hc := Real.cos_le_one p.1
    have hsq := sq_nonneg p.2
    have hp : p.2 = 0 := by
      have hs : p.2^2 = 0 := by unfold energy at h; nlinarith
      exact (sq_eq_zero_iff).mp hs
    refine ⟨hp,?_⟩
    unfold energy at h
    rw [hp] at h
    linarith
  · rintro ⟨hp,hc⟩
    simp [energy,hp,hc]

theorem energy_positive_on_small_sphere (r : ℝ) (hr : 0<r)
    (hπ : r < 2*Real.pi) (p : Plane) (hp : ‖p‖=r) : 0 < energy p := by
  by_contra! hnot
  have hz : energy p = 0 := le_antisymm hnot (energy_nonneg p)
  obtain ⟨hp2,hcos⟩ := (energy_zero_iff p).mp hz
  have hab : |p.1| < 2*Real.pi := calc
    |p.1| ≤ ‖p‖ := norm_fst_le p
    _ = r := hp
    _ < 2*Real.pi := hπ
  have hp1 : p.1 = 0 :=
    (Real.cos_eq_one_iff_of_lt_of_lt
      (lt_of_lt_of_le (neg_lt_neg hab) (neg_abs_le p.1))
      (lt_of_le_of_lt (le_abs_self p.1) hab)).mp hcos
  have hp0 : p = (0 : Plane) := Prod.ext hp1 hp2
  rw [hp0,norm_zero] at hp
  linarith

/-- A genuine positive energy barrier obtained by compactness, not supplied
as an additional local stability hypothesis. -/
theorem exists_positive_energy_barrier (r : ℝ) (hr : 0<r) (hπ : r<2*Real.pi) :
    ∃ m : ℝ,0<m ∧ ∀ p : Plane,‖p‖=r → m ≤ energy p := by
  obtain ⟨m,hm,hmin⟩ := (isCompact_sphere (0 : Plane) r).exists_forall_le'
    energy_smooth.continuous.continuousOn
    (fun p hp => energy_positive_on_small_sphere r hr hπ p
      (mem_sphere_zero_iff_norm.mp hp))
  exact ⟨m,hm,fun p hp => hmin p (mem_sphere_zero_iff_norm.mpr hp)⟩

theorem energy_conserved_on_global_curve (γ : ℝ → Plane)
    (hγ : IsMIntegralCurve (I := 𝓘(ℝ,Plane)) γ (hamiltonianVector planeSymplectic energy))
    (t : ℝ) (ht : 0≤t) : energy (γ t) = energy (γ 0) := by
  have hself : poissonBracket planeSymplectic energy energy = 0 := by
    funext p
    change planeTensor ![_,_] = 0
    rw [planeTensor_pair]
    ring
  exact Ch18FirstIntegralComplete.poisson_zero_const_on_integral_curve
    planeSymplectic energy energy energy_smooth hself γ 0 t
    (hγ.isMIntegralCurveOn (Icc 0 t)) t ⟨ht,le_rfl⟩ 0 ⟨le_rfl,ht⟩

/-- Lyapunov stability of the actual lower equilibrium for all genuine
global native Hamiltonian trajectories, with a proved neighborhood radius. -/
theorem lower_equilibrium_forwardStable : ForwardStableAt (0,0) := by
  intro ε hε
  let r : ℝ := min (ε/2) (Real.pi/2)
  have hr : 0<r := lt_min (by linarith) (by positivity)
  have hrε : r<ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrπ : r<2*Real.pi :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  obtain ⟨m,hm,hbarrier⟩ := exists_positive_energy_barrier r hr hrπ
  have hopen : IsOpen {p : Plane | ‖p‖<r ∧ energy p<m} :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt energy_smooth.continuous continuous_const)
  have hmem : (0 : Plane) ∈ {p : Plane | ‖p‖<r ∧ energy p<m} := by
    simpa [energy] using And.intro hr hm
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem)
  refine ⟨δ,hδ,?_⟩
  intro γ hγ hγ0 t ht
  have hinit : ‖γ 0‖<r ∧ energy (γ 0)<m := hδsub hγ0
  have hnorm : Continuous (fun s : ℝ => ‖γ s‖) := hγ.continuous.norm
  have htr : ‖γ t‖<r := by
    by_contra! hfar
    have hhit : r ∈ (fun s : ℝ => ‖γ s‖) '' Icc 0 t :=
      intermediate_value_Icc ht hnorm.continuousOn ⟨hinit.1.le,hfar⟩
    obtain ⟨s,hs,hse⟩ := hhit
    have hge := hbarrier (γ s) hse
    have he := energy_conserved_on_global_curve γ hγ s hs.1
    linarith [hinit.2]
  change dist (γ t) (0 : Plane) < ε
  rw [dist_zero_right]
  exact htr.trans hrε

theorem lower_native_equilibrium :
    hamiltonianVector planeSymplectic energy ((0,0) : Plane) = 0 := by
  rw [hamiltonianVector_eq]
  simp only [Real.sin_zero,neg_zero]
  rfl

theorem upper_native_equilibrium :
    hamiltonianVector planeSymplectic energy ((Real.pi,0) : Plane) = 0 := by
  rw [hamiltonianVector_eq]
  simp only [Real.sin_pi,neg_zero]
  rfl

/-- Both printed stability signs in the genuine native coordinate-plane model.
The upper sign has explicit all-time escaping witnesses. -/
theorem coordinate_lower_stable_upper_unstable :
    ForwardStableAt (0,0) ∧ ¬ ForwardStableAt (Real.pi,0) :=
  ⟨lower_equilibrium_forwardStable,upper_equilibrium_not_forwardStable⟩

#print axioms lower_native_equilibrium
#print axioms upper_native_equilibrium
#print axioms energy_zero_iff
#print axioms energy_positive_on_small_sphere
#print axioms exists_positive_energy_barrier
#print axioms energy_conserved_on_global_curve
#print axioms lower_equilibrium_forwardStable
#print axioms coordinate_lower_stable_upper_unstable
end CannasHarness.Smooth.Ch18PendulumStability
