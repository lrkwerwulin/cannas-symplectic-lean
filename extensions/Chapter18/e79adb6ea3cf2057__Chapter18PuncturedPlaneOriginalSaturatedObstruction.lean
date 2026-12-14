import CannasHarness.Chapter18PuncturedPlaneCompleteOriginalClocks
import CannasHarness.Chapter18ActualOriginalJointLevelLagrangian

/-! Actual original integrable-system fibers, identified with the
real vertical fibers by homeomorphisms. Even with every genuinely
original maximal clock complete and every value regular, the
whole saturated open preimage is not locally trivial at zero.
This only concerns the saturated interpretation in the prose
following 18.12, not the point-local Darboux conclusion. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
noncomputable section
open Set Function Filter Topology TopologicalSpace ChartedSpace Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18PuncturedPlane
open Ch18JointRegular

local notation "A" => actualPuncturedHamiltonianData
local notation "Y" => (Fin 1→ℝ)

def scalarJointHomeomorph : ℝ ≃ₜ Y where
  toFun b := fun _=>b
  invFun b := b 0
  left_inv _ := rfl
  right_inv b := funext (fun i=>congrArg b (Fin.eq_zero i).symm)
  continuous_toFun := continuous_pi (fun _=>continuous_id)
  continuous_invFun := continuous_apply 0

def originalJointFiberHomeomorph (b : ℝ) :
    (A).level (scalarJointHomeomorph b) ≃ₜ PuncturedPlaneFiber b where
  toFun p := ⟨p.val,congrFun p.property (0:Fin 1)⟩
  invFun p := ⟨p.val,funext (fun _=>p.property)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

theorem originalJointFiber_connectedComponent_exact (b : ℝ) (p : (A).level (scalarJointHomeomorph b)) :
    originalJointFiberHomeomorph b '' connectedComponent p =
      connectedComponent (originalJointFiberHomeomorph b p) := by
  let h := originalJointFiberHomeomorph b
  apply Subset.antisymm (h.continuous.image_connectedComponent_subset p)
  intro q hq
  have hT := h.symm.continuous.image_connectedComponent_subset (h p)
  have hh : h.symm q∈connectedComponent (h.symm (h p)) :=
    hT (mem_image_of_mem _ hq)
  have hS : h.symm (h p)=p := h.symm_apply_apply p
  exact ⟨h.symm q,hS ▸ hh,h.apply_symm_apply q⟩

theorem originalJointFiber_component_not_compact (b : ℝ)
    (p : (A).level (scalarJointHomeomorph b)) : ¬IsCompact (connectedComponent p) := by
  intro hc
  have hh := hc.image (originalJointFiberHomeomorph b).continuous
  rw [originalJointFiber_connectedComponent_exact b p] at hh
  exact everyPuncturedFiber_component_not_compact b _ hh

theorem actualPuncturedAllOriginalFibers_lagrangian (b : Y) :
    let Z := (A).level b
    ∃ C : ChartedSpace Y Z,
      letI := C
      ∃ (_ : IsManifold 𝓘(ℝ,Y) ∞ Z) (S : ClosedSubmanifold Y Z Plane PuncturedPlane),
        S.inclusion=Subtype.val ∧ IsLagrangianSubmanifold (A).form S := by
  obtain ⟨C,hD,S,hI,hL,_⟩ := actual_original_joint_regular_level_lagrangian
    (A).form (A).f (fun i=>(A).hamiltonian i |>.1) b (by simp [Module.finrank_prod])
    (fun p=>actualPunctured_jointMap_all_regular p.val) (fun p i j=>(A).involution p.val i j)
  exact ⟨C,hD,S,hI,hL⟩

def originalJointMapSaturatedTrivialAtZero : Prop :=
  ∃ U : Opens Y, (0:Y)∈U ∧
    ∃ e : {p : PuncturedPlane // actualJointIntegralMap (A).f p∈U} ≃ₜ (U×(A).level 0),
      ∀ p, (e p).1.val=actualJointIntegralMap (A).f p.val

theorem no_originalJointMap_saturated_triviality_at_zero :
    ¬originalJointMapSaturatedTrivialAtZero := by
  rintro ⟨U,h0,e,he⟩
  let V : Opens ℝ := ⟨scalarJointHomeomorph ⁻¹' (U:Set Y),U.isOpen.preimage scalarJointHomeomorph.continuous⟩
  have hV : (0:ℝ)∈V := h0
  have hBase (b : U) : scalarJointHomeomorph.symm b.val∈V := by
    change scalarJointHomeomorph (scalarJointHomeomorph.symm b.val)∈U
    rw [scalarJointHomeomorph.apply_symm_apply]
    exact b.property
  let T : U ≃ₜ V :=
    { toFun := fun b=>⟨scalarJointHomeomorph.symm b.val,hBase b⟩
      invFun := fun b=>⟨scalarJointHomeomorph b.val,b.property⟩
      left_inv := fun b=>Subtype.ext (scalarJointHomeomorph.apply_symm_apply b.val)
      right_inv := fun b=>Subtype.ext (scalarJointHomeomorph.symm_apply_apply b.val)
      continuous_toFun := (scalarJointHomeomorph.symm.continuous.comp continuous_subtype_val).subtype_mk hBase
      continuous_invFun := (scalarJointHomeomorph.continuous.comp continuous_subtype_val).subtype_mk
        (fun b : V=>b.property) }
  let e₀ : {p : PuncturedPlane // puncturedPlaneProjection p∈V} ≃ₜ U×(A).level 0 := e
  let e₁ := e₀.trans (T.prodCongr (originalJointFiberHomeomorph 0))
  refine no_puncturedPlane_saturated_triviality_at_zero ⟨V,hV,e₁,?_⟩
  intro p
  change (e₀ p).1.val 0=puncturedPlaneProjection p.val
  exact congrFun (he p) (0:Fin 1)

def completeRegularSaturatedObstruction : Prop :=
  ConnectedSpace PuncturedPlane ∧
    (∀ p : PuncturedPlane, Surjective (mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,Y) (actualJointIntegralMap (A).f) p)) ∧
    (∀ (i:Fin 1) (p:PuncturedPlane), (A).domain i p=univ) ∧
    connectedComponent positivePoint=positiveHalf ∧ connectedComponent negativePoint=negativeHalf ∧
    positiveHalf≠negativeHalf ∧
    (∀ p : PuncturedPlaneFiber 0, connectedComponent p=positiveHalf ∨ connectedComponent p=negativeHalf) ∧
    (∀ b : ℝ, b≠0 → ConnectedSpace (PuncturedPlaneFiber b)) ∧
    (∀ (b : ℝ) (p : (A).level (scalarJointHomeomorph b)), ¬IsCompact (connectedComponent p)) ∧
    ¬originalJointMapSaturatedTrivialAtZero

theorem actual_complete_regular_saturated_obstruction : completeRegularSaturatedObstruction :=
  ⟨puncturedPlane_connected,actualPunctured_jointMap_all_regular,
    actualPunctured_all_original_maximal_clocks_complete,
    zeroFiber_exactly_two_components.1,zeroFiber_exactly_two_components.2.1,
    zeroFiber_exactly_two_components.2.2.1,zeroFiber_exactly_two_components.2.2.2,
    fun _ hb=>puncturedNonzeroFiber_connected hb,originalJointFiber_component_not_compact,
    no_originalJointMap_saturated_triviality_at_zero⟩

#print axioms originalJointFiber_connectedComponent_exact
#print axioms originalJointFiber_component_not_compact
#print axioms actualPuncturedAllOriginalFibers_lagrangian
#print axioms no_originalJointMap_saturated_triviality_at_zero
#print axioms actual_complete_regular_saturated_obstruction
end CannasHarness.Smooth.Ch18PuncturedPlane
