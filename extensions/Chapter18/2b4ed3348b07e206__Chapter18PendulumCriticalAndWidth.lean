import CannasHarness.Chapter18HarmonicOscillator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.Basic

/-! Cannas HW13(b,c), print112/PDF120. Genuine coordinate Hamiltonian,
its native critical points modulo2π, and a same-connected-level-component
counterexample to the printed projection-width<π clause at regular energy1.
This module is in the literal (θ,ξ)-plane; it does not identify that plane
globally with T*S¹ and does not assert stability or complete flow. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18PendulumPhase
open Ch18OscillatorComplete

def energy (qp : Plane) : ℝ := qp.2 ^ 2 / 2 + (1 - Real.cos qp.1)

theorem energy_smooth : ContMDiff 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) ∞ energy := by
  apply ContDiff.contMDiff
  exact ((contDiff_id.snd.pow 2).div_const 2).add
    (contDiff_const.sub (Real.contDiff_cos.comp contDiff_id.fst))

def energyDerivative (qp : Plane) : Plane →L[ℝ] ℝ :=
  Real.sin qp.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    qp.2 • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem energy_hasFDerivAt (qp : Plane) : HasFDerivAt energy (energyDerivative qp) qp := by
  have hq := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := qp)
  have hp := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := qp)
  have hc := (Real.hasDerivAt_cos qp.1).comp_hasFDerivAt qp hq
  have h := ((hp.pow 2).mul_const ((2 : ℝ)⁻¹)).add ((hasFDerivAt_const (1:ℝ) qp).sub hc)
  change HasFDerivAt energy _ qp at h
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp [energyDerivative]
  ring

theorem energy_mfderiv (qp : Plane) :
    mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) energy qp = energyDerivative qp := by
  rw [mfderiv_eq_fderiv]
  exact (energy_hasFDerivAt qp).fderiv

/-- The true native Hamiltonian field for the literal dq∧dp form. -/
theorem hamiltonianVector_eq (qp : Plane) :
    hamiltonianVector planeSymplectic energy qp = (qp.2,-Real.sin qp.1) := by
  apply (contractionEquiv planeSymplectic qp).injective
  change (contractionEquiv planeSymplectic qp)
    ((contractionEquiv planeSymplectic qp).symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  ext vs
  have hv : vs = ![vs 0] := by funext i; fin_cases i; rfl
  rw [hv]
  change mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) energy qp (vs 0) =
    planeTensor ![(qp.2,-Real.sin qp.1),vs 0]
  rw [energy_mfderiv,planeTensor_pair]
  change Real.sin qp.1 * (vs 0).1 + qp.2 * (vs 0).2 =
    qp.2 * (vs 0).2 - (vs 0).1 * (-Real.sin qp.1)
  ring

theorem critical_iff (qp : Plane) :
    mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) energy qp = 0 ↔
      qp.2 = 0 ∧ Real.sin qp.1 = 0 := by
  rw [energy_mfderiv]
  constructor
  · intro h
    have hs := congrArg (fun L : Plane →L[ℝ] ℝ => L (1,0)) h
    have hp := congrArg (fun L : Plane →L[ℝ] ℝ => L (0,1)) h
    exact ⟨by simpa [energyDerivative] using hp,by simpa [energyDerivative] using hs⟩
  · rintro ⟨hp,hs⟩
    simp [energyDerivative,hp,hs]

/-- Literal modulo2π classification, both branches constructed and exhaustive. -/
theorem critical_iff_two_modulo_classes (qp : Plane) :
    mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) energy qp = 0 ↔
      qp.2 = 0 ∧ ((∃ n : ℤ, (n:ℝ) * (2 * Real.pi) = qp.1) ∨
        (∃ n : ℤ, Real.pi + (n:ℝ) * (2 * Real.pi) = qp.1)) := by
  rw [critical_iff,Real.sin_eq_zero_iff_cos_eq,
    Real.cos_eq_one_iff,Real.cos_eq_neg_one_iff]

theorem energy_critical_values (qp : Plane)
    (hq : mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) energy qp = 0) :
    energy qp = 0 ∨ energy qp = 2 := by
  obtain ⟨hp,hs⟩ := (critical_iff qp).mp hq
  rcases Real.sin_eq_zero_iff_cos_eq.mp hs with hc | hc
  · left; norm_num [energy,hp,hc]
  · right; norm_num [energy,hp,hc]

@[simp] theorem energy_stable_point : energy (0,0) = 0 := by simp [energy]
@[simp] theorem energy_unstable_point : energy (Real.pi,0) = 2 := by norm_num [energy]

theorem level_one_regular (qp : Plane) (hq : energy qp = 1) :
    mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) energy qp ≠ 0 := by
  intro hc
  rcases energy_critical_values qp hc with hz | ht <;> linarith

def levelOne : Set Plane := {qp | energy qp = 1}
def leftTurning : Plane := (-Real.pi / 2,0)
def rightTurning : Plane := (Real.pi / 2,0)
def upperArch (θ : ℝ) : Plane := (θ,Real.sqrt (2 * Real.cos θ))

theorem upperArch_continuous : Continuous upperArch :=
  continuous_id.prodMk (Real.continuous_sqrt.comp (continuous_const.mul Real.continuous_cos))

theorem upperArch_energy (θ : ℝ) (hθ : θ ∈ Icc (-Real.pi/2) (Real.pi/2)) :
    energy (upperArch θ) = 1 := by
  have hc := Real.cos_nonneg_of_mem_Icc (show θ ∈ Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [hθ.1],hθ.2⟩)
  change Real.sqrt (2 * Real.cos θ)^2 / 2 + (1-Real.cos θ) = 1
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem upperArch_left : upperArch (-Real.pi/2) = leftTurning := by
  simp [upperArch,leftTurning,show -Real.pi/2 = -(Real.pi/2) by ring]
theorem upperArch_right : upperArch (Real.pi/2) = rightTurning := by
  simp [upperArch,rightTurning]

/-- A genuine connected subset of the regular energy level joins the two turning
points. No same-component premise or topology of closed orbits is assumed. -/
theorem both_turning_in_same_connectedComponent :
    leftTurning ∈ connectedComponentIn levelOne leftTurning ∧
      rightTurning ∈ connectedComponentIn levelOne leftTurning := by
  let A := upperArch '' Icc (-Real.pi/2) (Real.pi/2)
  have hπ : (0:ℝ) < Real.pi := Real.pi_pos
  have hpre : IsPreconnected A :=
    isPreconnected_Icc.image _ upperArch_continuous.continuousOn
  have hL : leftTurning ∈ A := by
    exact ⟨-Real.pi/2,⟨le_rfl,by linarith⟩,upperArch_left⟩
  have hR : rightTurning ∈ A := by
    exact ⟨Real.pi/2,⟨by linarith,le_rfl⟩,upperArch_right⟩
  have hsub : A ⊆ levelOne := by
    rintro _ ⟨θ,hθ,rfl⟩
    exact upperArch_energy θ hθ
  have hall := hpre.subset_connectedComponentIn hL hsub
  exact ⟨hall hL,hall hR⟩

/-- Native refutation of the printed strict width bound: even the regular level1
has a connected component whose projection cannot fit in any interval shorter
than π. The intended separatrix energy from(c) is2, so0<1<2. -/
theorem no_projection_interval_shorter_than_pi :
    ¬ ∃ a b : ℝ, b-a < Real.pi ∧
      Prod.fst '' connectedComponentIn levelOne leftTurning ⊆ Icc a b := by
  rintro ⟨a,b,hab,hsub⟩
  obtain ⟨hL,hR⟩ := both_turning_in_same_connectedComponent
  have hl := hsub (show (-Real.pi/2) ∈
      Prod.fst '' connectedComponentIn levelOne leftTurning from ⟨leftTurning,hL,rfl⟩)
  have hr := hsub (show (Real.pi/2) ∈
      Prod.fst '' connectedComponentIn levelOne leftTurning from ⟨rightTurning,hR,rfl⟩)
  linarith [hl.1,hr.2]

theorem literal_width_clause_counterexample :
    (0:ℝ) < 1 ∧ (1:ℝ) < 2 ∧
    (∀ qp ∈ levelOne, mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) energy qp ≠ 0) ∧
    ¬ ∃ a b : ℝ, b-a < Real.pi ∧
      Prod.fst '' connectedComponentIn levelOne leftTurning ⊆ Icc a b :=
  ⟨by norm_num,by norm_num,fun qp hq => level_one_regular qp hq,
    no_projection_interval_shorter_than_pi⟩

/-- The low-energy strict projection clause, on the connected-component
reading of the printed closed curves, without presuming any orbit topology. -/
def printedShortProjectionClause (c : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → h < c → ∀ p : Plane, energy p = h →
    ∃ a b : ℝ, b-a < Real.pi ∧
      Prod.fst '' connectedComponentIn {q : Plane | energy q = h} p ⊆ Icc a b

/-- No positive critical transition energy can make the printed strict-width
clause true. Thus the incompatibility with the critical-threshold part of(c)
is derived, rather than merely choosing c=2 as an extra assumption. -/
theorem no_positive_critical_threshold_satisfies_printed_width (c : ℝ) (hc : 0 < c)
    (u : Plane) (hu : mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) energy u = 0) (he : energy u = c) :
    ¬ printedShortProjectionClause c := by
  have hc2 : c = 2 := by
    rcases energy_critical_values u hu with h0 | h2 <;> linarith
  intro hw
  have hL : energy leftTurning = 1 := by
    rw [← upperArch_left]
    exact upperArch_energy _ ⟨le_rfl,by linarith [Real.pi_pos]⟩
  exact no_projection_interval_shorter_than_pi
    (hw 1 (by norm_num) (by linarith) leftTurning hL)

#print axioms no_positive_critical_threshold_satisfies_printed_width
#print axioms energy_hasFDerivAt
#print axioms hamiltonianVector_eq
#print axioms critical_iff_two_modulo_classes
#print axioms energy_critical_values
#print axioms level_one_regular
#print axioms both_turning_in_same_connectedComponent
#print axioms no_projection_interval_shorter_than_pi
#print axioms literal_width_clause_counterexample
end CannasHarness.Smooth.Ch18PendulumPhase
