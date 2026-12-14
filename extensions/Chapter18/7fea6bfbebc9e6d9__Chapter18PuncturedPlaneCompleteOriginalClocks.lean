import CannasHarness.Chapter18PuncturedPlaneOriginalHamiltonian
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! At every initial punctured point the original maximal Hamiltonian
clock is genuinely complete. Arbitrary finite ambient intervals are
obtained from the actual bound one and compact-ball Picard–Lindelöf;
uniqueness against the zero solution prevents a punctured trajectory
reaching the origin at any finite time, including negative times.
The lifted curve is then identified with the original maximal clock
by native uniqueness and maximality. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold NNReal
namespace CannasHarness.Smooth.Ch18PuncturedPlane
open Ch18JointRegular Ch06ActualTimeFlow

local notation "IP" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "A" => actualPuncturedHamiltonianData

theorem boundedAmbientVertical_solution_on_each_interval (p : Plane) (r : ℝ) (hr : 0<r) :
    ∃ γ : ℝ→Plane, γ 0=p ∧
      ∀ t∈Ioo (-r) r, HasDerivAt γ (ambientVerticalField (γ t)) t := by
  let s : ℝ≥0 := ⟨r,hr.le⟩
  let t₀ : Icc (-r) r := ⟨0,⟨by linarith,hr.le⟩⟩
  let B := Metric.closedBall p r
  have h : ContDiffOn ℝ ∞ ambientVerticalField B := ambientVerticalField_smooth.contDiffOn
  obtain ⟨K,hK⟩ := h.exists_lipschitzOnWith (by simp) (convex_closedBall p r) (isCompact_closedBall p r)
  have hTime : (1:ℝ)*max (r-(t₀:ℝ)) ((t₀:ℝ)-(-r))≤(s:ℝ)-(0:ℝ) := by
    change (1:ℝ)*max (r-0) (0-(-r))≤r-0
    simp
  have hPL : IsPicardLindelof (fun _ => ambientVerticalField) t₀ p s 0 1 K :=
    IsPicardLindelof.of_time_independent (fun y _ => ambientVerticalField_bound y) hK hTime
  obtain ⟨γ,h0,hγ⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨γ,h0,fun t ht =>
    (hγ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

theorem actualAmbientVertical_trajectory_cannot_hit_origin (p : PuncturedPlane)
    (r : ℝ) (hr : 0<r) (γ : ℝ→Plane) (h0 : γ 0=p.val)
    (hγ : ∀ t∈Ioo (-r) r, HasDerivAt γ (ambientVerticalField (γ t)) t) :
    ∀ t∈Ioo (-r) r, γ t≠0 := by
  let V : ActualTimeField Plane Plane := fun _ z => ambientVerticalField z
  have hV : SmoothTimeField V := actualAmbientVerticalSmoothField.smooth.comp contMDiff_fst
  have hΓ : ActualTimeSolutionOn V (Ioo (-r) r) γ :=
    fun t ht => (hγ t ht).hasFDerivAt.hasMFDerivAt
  let η : ℝ→Plane := fun _ => 0
  have hη : ActualTimeSolutionOn V (Ioo (-r) r) η := by
    intro t _
    have hc : HasMFDerivAt IR IP η t (0:ℝ→L[ℝ]Plane) := hasMFDerivAt_const _ _
    apply hc.congr_mfderiv
    change (0:ℝ→L[ℝ]Plane)=timeLine (D:=Plane) (ambientVerticalField 0)
    rw [ambientVerticalField_zero]
    apply ContinuousLinearMap.ext
    intro u
    exact (smul_zero u).symm
  intro t ht he
  have hE := native_time_solution_unique V hV ht γ η hΓ hη he
  have hI : (0:ℝ)∈Ioo (-r) r := ⟨by linarith,hr⟩
  exact p.property (h0.symm.trans (hE hI))

/-- Arbitrary finite intervals have a native solution in the actual
punctured manifold, not only in the extension across its removed
point. Its velocity is the original Hamiltonian field. -/
theorem actualPuncturedOriginalClock_solution_on_each_interval
    (i : Fin 1) (p : PuncturedPlane) (r : ℝ) (hr : 0<r) :
    ∃ α : ℝ→PuncturedPlane, α 0=p ∧
      ActualTimeSolutionOn ((A).stationary i) (Ioo (-r) r) α := by
  obtain ⟨γ,h0,hγ⟩ := boundedAmbientVertical_solution_on_each_interval p.val r hr
  have hAvoid := actualAmbientVertical_trajectory_cannot_hit_origin p r hr γ h0 hγ
  let j := actualOpenInclusion_nativePartialDiffeomorph (E:=Plane) puncturedPlaneOpen p
  let g := j.invFun
  let α : ℝ→PuncturedPlane := g ∘ γ
  have hSize (t : ℝ) (ht : t∈Ioo (-r) r) : γ t∈j.target := hAvoid t ht
  have hVal (t : ℝ) (ht : t∈Ioo (-r) r) : (α t).val=γ t := j.right_inv (hSize t ht)
  have hI : (0:ℝ)∈Ioo (-r) r := ⟨by linarith,hr⟩
  refine ⟨α, Subtype.ext ((hVal 0 hI).trans h0), ?_⟩
  intro t ht
  have hg : MDifferentiableAt IP IP g (γ t) :=
    (j.contMDiffOn_invFun.contMDiffAt (j.open_target.mem_nhds (hSize t ht))).mdifferentiableAt (by simp)
  have hγD : HasMFDerivAt IR IP γ t (timeLine (D:=Plane) (ambientVerticalField (γ t))) :=
    (hγ t ht).hasFDerivAt.hasMFDerivAt
  let D : Plane→L[ℝ]Plane := mfderiv IP IP g (γ t)
  have hD : D=ContinuousLinearMap.id ℝ Plane := by
    change (show Plane→L[ℝ]Plane from mfderiv IP IP g (γ t))=ContinuousLinearMap.id ℝ Plane
    exact hVal t ht ▸ actualOpenInclusion_nativeInverse_mfderiv_identity puncturedPlaneOpen p (α t)
  have hh := hg.hasMFDerivAt.comp t hγD
  change HasMFDerivAt IR IP α t (D.comp (timeLine (D:=Plane) (ambientVerticalField (γ t)))) at hh
  rw [hD,ContinuousLinearMap.id_comp] at hh
  change HasMFDerivAt IR IP α t (timeLine (D:=Plane) (ambientVerticalField (α t).val))
  rw [hVal t ht]
  exact hh

theorem actualPunctured_all_original_maximal_clocks_complete (i : Fin 1) (p : PuncturedPlane) :
    (A).domain i p=univ := by
  apply Subset.antisymm (subset_univ _)
  intro t _
  let r := |t|+1
  have hr : 0<r := by dsimp [r]; positivity
  have h0 : (0:ℝ)∈Ioo (-r) r := ⟨by linarith,hr⟩
  have ht : t∈Ioo (-r) r := abs_lt.mp (by dsimp [r]; linarith)
  obtain ⟨γ,hγ0,hγ⟩ := actualPuncturedOriginalClock_solution_on_each_interval i p r hr
  have h := actualMaximalTimeEval_extends ((A).stationary_smooth i) isOpen_Ioo
    ordConnected_Ioo h0 γ hγ hγ0
  exact h.1 ht

theorem actualPunctured_original_clock_preserves_projection (i : Fin 1) (t : ℝ) (p : PuncturedPlane) :
    puncturedPlaneProjection ((A).clock i t p)=puncturedPlaneProjection p :=
  (A).clock_integral i 0 p (actualPunctured_all_original_maximal_clocks_complete i p ▸ mem_univ t)

#print axioms boundedAmbientVertical_solution_on_each_interval
#print axioms actualAmbientVertical_trajectory_cannot_hit_origin
#print axioms actualPunctured_all_original_maximal_clocks_complete
#print axioms actualPunctured_original_clock_preserves_projection
end CannasHarness.Smooth.Ch18PuncturedPlane
