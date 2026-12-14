import CannasHarness.Chapter18ActualAdmissibleJointClockDomain
import CannasHarness.Chapter18ActualCompactBandFullEndpointTensor

/-! Pull back the actual original ambient form by a variable-time
admissible Hamiltonian clock. The correction term is exactly the
time differential wedged with the literal original Hamiltonian
differential. This is a pointwise finite-time identity, requiring
neither compact fibers nor complete flows. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch18JointRegular
open Ch06ActualTimeFlow

section scalar
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
private theorem realTwoTensor_smul_left_local (W : V[⋀^Fin 2]→L[ℝ]ℝ) (a : ℝ) (u v : V) :
    W ![a • u,v]=a*W ![u,v] := by
  let q : Fin 2→V := ![0,v]
  have h (w : V) : Function.update q 0 w=![w,v] := by
    funext j
    fin_cases j <;> simp [q,Function.update]
  have := W.toAlternatingMap.map_update_smul q (0:Fin 2) a u
  rwa [h,h,smul_eq_mul] at this

private theorem realTwoTensor_smul_right_local (W : V[⋀^Fin 2]→L[ℝ]ℝ) (a : ℝ) (u v : V) :
    W ![u,a • v]=a*W ![u,v] := by
  rw [realTwoTensor_swap W u (a • v),realTwoTensor_smul_left_local,
    ←mul_neg,←realTwoTensor_swap W u v]
end scalar

variable {n : ℕ} {E M F X : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace X] [ChartedSpace F X]
local notation "IM" => 𝓘(ℝ,E)
local notation "IX" => 𝓘(ℝ,F)
local notation "IR" => 𝓘(ℝ,ℝ)

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

theorem actualVariableClock_pullback_eval_at_admissible (i : Fin n)
    (s : X→ℝ) (p : X→M) (x : X)
    (hs : ContMDiffAt IX IR ∞ s x) (hp : ContMDiffAt IX IM ∞ p x)
    (hD : s x∈H.domain i (p x)) (u v : F) :
    Form.eval₂ (Form.pullback (E:=F) (F:=E) (fun z => H.clock i (s z) (p z)) H.form.form) x u v =
      Form.eval₂ (Form.pullback (E:=F) (F:=E) p H.form.form) x u v +
        (show F→L[ℝ]ℝ from mfderiv IX IR s x) u *
          (show F→L[ℝ]ℝ from mfderiv IX IR (H.f i ∘ p) x) v -
        (show F→L[ℝ]ℝ from mfderiv IX IR s x) v *
          (show F→L[ℝ]ℝ from mfderiv IX IR (H.f i ∘ p) x) u := by
  let t := s x
  let g : X→M := fun z => H.clock i (s z) (p z)
  let q := g x
  let L : E→L[ℝ]E := mfderiv IM IM (H.clock i t) (p x)
  let Q : F→L[ℝ]E := mfderiv IX IM p x
  let D : F→L[ℝ]ℝ := mfderiv IX IR s x
  let A : F→L[ℝ]ℝ := mfderiv IX IR (H.f i ∘ p) x
  let Z : E := (H.field i).atPoint q
  let Ω : E[⋀^Fin 2]→L[ℝ]ℝ := H.form.form q
  let J : F→L[ℝ]E := mfderiv IX IM g x
  have hpD := (hp.mdifferentiableAt (by simp)).hasMFDerivAt
  have hsD := (hs.mdifferentiableAt (by simp)).hasMFDerivAt
  have hG := (H.clock_hasMFDerivAt_joint_admissible i hD).comp x (hsD.prodMk hpD)
  have hG' (w : F) : J w = D w • Z+L (Q w) :=
    DFunLike.congr_fun hG.mfderiv w
  have hFix : MDifferentiableAt IM IM (H.clock i t) (p x) :=
    (H.clock_isLocalDiffeomorphAt_admissible i hD).mdifferentiableAt (by simp)
  have he : H.f i ∘ H.clock i t =ᶠ[𝓝 (p x)] H.f i := by
    have hO : IsOpen {y : M | t∈H.domain i y} :=
      (H.clock_open_smooth i).1.preimage (continuous_const.prodMk continuous_id)
    filter_upwards [hO.mem_nhds hD] with y hy
    exact H.clock_integral i i y hy
  have hL := mfderiv_comp (p x) ((H.hamiltonian i).1.mdifferentiableAt (by simp)) hFix
  rw [he.mfderiv_eq] at hL
  have hQ := mfderiv_comp x ((H.hamiltonian i).1.mdifferentiableAt (by simp)) hpD.mdifferentiableAt
  have hMixed (w : F) : Ω ![Z,L (Q w)] = A w := by
    calc
      _ = mfderiv IM IR (H.f i) q (L (Q w)) := (H.hamiltonian i).2 q (L (Q w))
      _ = mfderiv IM IR (H.f i) (p x) (Q w) := (DFunLike.congr_fun hL (Q w)).symm
      _ = A w := (DFunLike.congr_fun hQ w).symm
  have hFlat : Ω ![L (Q u),L (Q v)] = H.form.form (p x) ![Q u,Q v] := by
    have hP := H.clock_preserves_at_admissible_time i hD
    have h := congrArg (fun w : E[⋀^Fin 2]→L[ℝ]ℝ => w ![Q u,Q v]) hP
    change Form.eval₂ (Form.pullback (H.clock i t) H.form.form) (p x) (Q u) (Q v) = _ at h
    rw [actualCompactPeriod_pullback_eval₂] at h
    exact h
  have hRev : Ω ![L (Q u),Z] = -(A u) :=
    (realTwoTensor_swap Ω (L (Q u)) Z).trans (congrArg Neg.neg (hMixed u))
  have hZero : Ω ![Z,Z]=0 :=
    Ω.toAlternatingMap.map_eq_zero_of_eq ![Z,Z]
      (i:=0) (j:=1) rfl (by decide : (0:Fin 2)≠1)
  rw [actualCompactPeriod_pullback_eval₂,actualCompactPeriod_pullback_eval₂]
  change Ω ![J u,J v] =
    H.form.form (p x) ![Q u,Q v]+D u*A v-D v*A u
  rw [hG' u,hG' v]
  simp only [realTwoTensor_add_first,realTwoTensor_add_second,realTwoTensor_smul_left_local,
    realTwoTensor_smul_right_local,hZero,hMixed v,hRev,hFlat]
  ring

end ActualJointHamiltonianData

#print axioms ActualJointHamiltonianData.actualVariableClock_pullback_eval_at_admissible
end CannasHarness.Smooth.Ch18JointRegular
