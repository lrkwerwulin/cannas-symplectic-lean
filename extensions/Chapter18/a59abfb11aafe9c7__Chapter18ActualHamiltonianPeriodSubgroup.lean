import CannasHarness.Chapter18ActualJointLevelHomogeneousComponents
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.Algebra.Group.Quotient

/-! The actual orbit of signed native Hamiltonian curves is a local
diffeomorphism at each real parameter, not just the origin. Its
period subgroup is the literal stabilizer, closed and discrete in
the inherited topology. No arithmetic lattice classification is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000
noncomputable section

open Set Filter Function Topology ChartedSpace Manifold Bundle
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch18JointRegular

section affine
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IV" => 𝓘(ℝ,V)

/-- Actual affine translation in the Euclidean parameter space. -/
def nativeRealParamSubDiffeomorph (t : V) : V ≃ₘ^∞⟮IV, IV⟯ V where
  toEquiv := {
    toFun := fun x => x + (-t)
    invFun := fun x => x + t
    left_inv := fun x => by simp [add_assoc]
    right_inv := fun x => by simp [add_assoc] }
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

end affine

variable {n : ℕ} {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [FiniteDimensional ℝ E]
local notation "IM" => 𝓘(ℝ,E)
local notation "Y" => (Fin n → ℝ)
local notation "IY" => 𝓘(ℝ,Fin n → ℝ)

namespace ActualJointHamiltonianData
variable (H : ActualJointHamiltonianData n E M)

theorem flowOrbit_all_localDiffeo {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) :
    letI := D.chartedSpace
    IsLocalDiffeomorph IY IY ∞ (H.flowOrbit hc p) := by
  letI := D.chartedSpace
  letI := D.isManifold
  intro t
  let q := H.flowOrbit hc p t
  let T := nativeRealParamSubDiffeomorph t
  let a := H.flowAction hc
  have hTz : T t = 0 := by
    change t + (-t) = 0
    exact add_neg_cancel t
  have he : H.flowOrbit hc p = H.flowOrbit hc q ∘ T := by
    funext s
    change a.vadd s p = a.vadd (s + (-t)) (a.vadd t p)
    calc
      _ = a.vadd ((s + (-t)) + t) p :=
        congrArg (fun v => a.vadd v p) (by rw [add_assoc,neg_add_cancel,add_zero])
      _ = _ := a.add_vadd _ _ _
  have hq := H.flowOrbit_origin_localDiffeo hc D hdim hreg q
  rw [he]
  have hq' : IsLocalDiffeomorphAt IY IY ∞ (H.flowOrbit hc q) (T t) := by
    rw [hTz]
    exact hq
  exact IsLocalDiffeomorphAt.comp (I := IY) (J := IY) (K := IY) (P := H.level c) (n := ∞) (T.isLocalDiffeomorph t) hq'

/-- Literal period subgroup of the actual R-power action. -/
def periodGroup {c : Y} (hc : H.CompleteOnLevel c) (p : H.level c) : AddSubgroup Y :=
  letI := H.flowAction hc
  AddAction.stabilizer Y p

theorem mem_periodGroup {c : Y} (hc : H.CompleteOnLevel c) (p : H.level c) (t : Y) :
    t ∈ H.periodGroup hc p ↔ H.flowOrbit hc p t = p := Iff.rfl

theorem periodGroup_closed {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c) (p : H.level c) :
    IsClosed (H.periodGroup hc p : Set Y) := by
  letI := D.chartedSpace
  letI := D.isManifold
  change IsClosed {t : Y | H.flowOrbit hc p t = p}
  exact isClosed_eq (H.flowOrbit_smooth hc D p).continuous continuous_const

/-- Each actual period is isolated inside the actual period subgroup,
using the actual orbit's local injective patch at that period. -/
theorem periodGroup_discrete {c : Y} (hc : H.CompleteOnLevel c)
    (D : JointRegularAtlasData (E := E) Y (actualJointIntegralMap H.f) c)
    (hdim : Module.finrank ℝ E = 2*n)
    (hreg : ∀ p : H.level c, Surjective (mfderiv IM IY (actualJointIntegralMap H.f) p.val))
    (p : H.level c) : DiscreteTopology (H.periodGroup hc p) := by
  letI := D.chartedSpace
  letI := D.isManifold
  let Γ := H.periodGroup hc p
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro u
  obtain ⟨φ,hu,hφ⟩ := H.flowOrbit_all_localDiffeo hc D hdim hreg p u.val
  have hs : (Subtype.val : Γ → Y) ⁻¹' φ.source = {u} := by
    ext v
    constructor
    · intro hv
      apply mem_singleton_iff.mpr
      apply Subtype.ext
      apply φ.toPartialEquiv.injOn hv hu
      have hpv := (H.mem_periodGroup hc p v.val).mp v.property
      have hpu := (H.mem_periodGroup hc p u.val).mp u.property
      exact (hφ hv).symm.trans (hpv.trans (hpu.symm.trans (hφ hu)))
    · rintro rfl
      exact hu
  rw [← hs]
  exact φ.open_source.preimage continuous_subtype_val

end ActualJointHamiltonianData
#print axioms nativeRealParamSubDiffeomorph
#print axioms ActualJointHamiltonianData.flowOrbit_all_localDiffeo
#print axioms ActualJointHamiltonianData.periodGroup_closed
#print axioms ActualJointHamiltonianData.periodGroup_discrete
end CannasHarness.Smooth.Ch18JointRegular
