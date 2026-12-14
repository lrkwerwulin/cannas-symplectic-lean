import CannasHarness.Chapter18ActualAdmissibleVariableClockTensor

/-! Finite exact ordered original flows with variable real times.
Each pulled-back original Hamiltonian differential may be carried
back through the earlier clocks by actual conservation on a germ.
Thus the complete pullback formula is proved on the actual joint
admissibility domain, not a supplied action or a saturated long-time
neighborhood. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18JointRegular

variable {n : ℕ} {E M F X : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X] [ChartedSpace F X]
local notation "IM" => 𝓘(ℝ,E)
local notation "IX" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

theorem actualOrderedVariableClocks_pullback_eval_at_admissible {k : ℕ}
    (j : Fin k→Fin n) (s : X→Fin k→ℝ) (p : X→M) (x : X)
    (hs : ∀ i, ContMDiffAt IX IR ∞ (fun z => s z i) x)
    (hp : ContMDiffAt IX IM ∞ p x)
    (hD : orderedNativeClocks_admissible k (fun i=>H.clock (j i))
      (fun i=>H.domainSet (j i)) (s x) (p x)) (u v : F) :
    Form.eval₂ (Form.pullback (E:=F) (F:=E)
      (fun z=>orderedNativeClocks (fun i=>H.clock (j i)) (s z) (p z)) H.form.form) x u v =
      Form.eval₂ (Form.pullback (E:=F) (F:=E) p H.form.form) x u v +
      ∑ i : Fin k, ((show F→L[ℝ]ℝ from mfderiv IX IR (fun z=>s z i) x) u *
          (show F→L[ℝ]ℝ from mfderiv IX IR (H.f (j i) ∘ p) x) v -
        (show F→L[ℝ]ℝ from mfderiv IX IR (fun z=>s z i) x) v *
          (show F→L[ℝ]ℝ from mfderiv IX IR (H.f (j i) ∘ p) x) u) := by
  induction k with
  | zero => simp [orderedNativeClocks]
  | succ k ih =>
    let j' : Fin k→Fin n := fun i => j i.succ
    let G : Fin k→ℝ→M→M := fun i => H.clock (j' i)
    let D : Fin k→Set (ℝ×M) := fun i => H.domainSet (j' i)
    let s' : X→Fin k→ℝ := fun z i => s z i.succ
    let q : X→M := fun z => orderedNativeClocks G (s' z) (p z)
    have ht : orderedNativeClocks_admissible k G D (s' x) (p x) := hD.1
    have hh : s x 0∈H.domain (j 0) (q x) := hD.2
    have hs' : ∀ i, ContMDiffAt IX IR ∞ (fun z=>s' z i) x := fun i => hs i.succ
    have hq := orderedNativeClocks_actual_smooth_near IX G D
      (fun i => (H.clock_open_smooth (j' i)).1) (fun i => (H.clock_open_smooth (j' i)).2)
      s' p x hs' hp ht
    have hStable : H.f (j 0) ∘ q =ᶠ[𝓝 x] H.f (j 0) ∘ p := by
      filter_upwards [hq.2] with z hz
      exact orderedNativeClocks_invariant_at_admissible G D (H.f (j 0))
        (fun i _ y hy => H.clock_integral (j' i) (j 0) y hy) (s' z) (p z) hz
    have hHead := H.actualVariableClock_pullback_eval_at_admissible (j 0) (fun z=>s z 0)
      q x (hs 0) hq.1 hh u v
    have hTail := ih j' s' hs' ht
    rw [hStable.mfderiv_eq] at hHead
    change Form.eval₂ (Form.pullback (E:=F) (F:=E) (fun z=>H.clock (j 0) (s z 0) (q z))
      H.form.form) x u v = _
    rw [hHead,hTail,Fin.sum_univ_succ]
    ring

theorem actualAdmissibleAmbientEndpoint_pullback_eval (s : X→Fin n→ℝ) (p : X→M) (x : X)
    (hs : ∀ i, ContMDiffAt IX IR ∞ (fun z => s z i) x)
    (hp : ContMDiffAt IX IM ∞ p x)
    (hD : H.actualAmbientJointEndpointAdmissible (s x) (p x)) (u v : F) :
    Form.eval₂ (Form.pullback (E:=F) (F:=E)
      (fun z=>H.actualAmbientJointEndpoint (s z) (p z)) H.form.form) x u v =
      Form.eval₂ (Form.pullback (E:=F) (F:=E) p H.form.form) x u v +
      ∑ i : Fin n, ((show F→L[ℝ]ℝ from mfderiv IX IR (fun z=>s z i) x) u *
          (show F→L[ℝ]ℝ from mfderiv IX IR (H.f i ∘ p) x) v -
        (show F→L[ℝ]ℝ from mfderiv IX IR (fun z=>s z i) x) v *
          (show F→L[ℝ]ℝ from mfderiv IX IR (H.f i ∘ p) x) u) :=
  H.actualOrderedVariableClocks_pullback_eval_at_admissible id s p x hs hp hD u v

end ActualJointHamiltonianData

#print axioms ActualJointHamiltonianData.actualOrderedVariableClocks_pullback_eval_at_admissible
#print axioms ActualJointHamiltonianData.actualAdmissibleAmbientEndpoint_pullback_eval
end CannasHarness.Smooth.Ch18JointRegular
