import CannasHarness.Chapter03ActualDeRhamZeroQuotient

/-! The actual global degree-zero de Rham quotient is linearly equivalent
to all real-valued functions on the literal connected-components quotient.
There is no assumed connectedness, finiteness, or finite support. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace CannasHarness.Smooth.Ch03DeRhamZero
open Ch03DeRhamOne

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

def actualZeroCocycleComponentValues (a : actualGlobalZeroCocycles E M) :
    ConnectedComponents M → ℝ :=
  Quotient.lift (nativeZeroFormValue a.val) (fun x y h => by
    have heq : connectedComponent x = connectedComponent y := h
    have hy : y ∈ connectedComponent x := heq.symm ▸ mem_connectedComponent
    exact ((actual_global_zero_cocycle_iff_locally_constant a.val).mp a.prop).apply_eq_of_isPreconnected
      isPreconnected_connectedComponent mem_connectedComponent hy)

@[simp] theorem actual_zero_cocycle_component_values_mk
    (a : actualGlobalZeroCocycles E M) (x : M) :
    actualZeroCocycleComponentValues a (ConnectedComponents.mk x) = nativeZeroFormValue a.val x :=
  rfl

/-- The true chart balls make the original source locally path-connected. -/
theorem actual_zero_deRham_manifold_locallyConnected (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F M] : LocallyConnectedSpace M := by
  letI : LocPathConnectedSpace F := LocPathConnectedSpace.of_bases (fun _ => Metric.nhds_basis_ball)
    (fun x r hr => (convex_ball x r).isPathConnected ⟨x,Metric.mem_ball_self hr⟩)
  letI : LocPathConnectedSpace M := ChartedSpace.locPathConnectedSpace F M
  infer_instance

def actualZeroCocycleFromComponentValues (f : ConnectedComponents M → ℝ) :
    actualGlobalZeroCocycles E M := by
  let A := nativeScalarPotentialZeroForm (E:=E) (f ∘ ConnectedComponents.mk)
  letI : LocallyConnectedSpace M := actual_zero_deRham_manifold_locallyConnected E
  refine ⟨A,(actual_global_zero_cocycle_iff_locally_constant A).mpr ?_⟩
  rw [native_zero_form_value_scalar_potential]
  exact IsLocallyConstant.of_constant_on_connected_components (fun x y hy =>
    congrArg f (ConnectedComponents.coe_eq_coe'.mpr hy))

def actualZeroCocyclesEquivComponentValues :
    actualGlobalZeroCocycles E M ≃ₗ[ℝ] (ConnectedComponents M → ℝ) where
  toFun := actualZeroCocycleComponentValues
  invFun := actualZeroCocycleFromComponentValues
  left_inv a := by
    apply Subtype.ext
    apply native_zero_form_value_injective
    funext p
    rfl
  right_inv f := by
    funext c
    obtain ⟨p,rfl⟩ := ConnectedComponents.surjective_coe c
    rfl
  map_add' a b := by
    funext c
    obtain ⟨p,rfl⟩ := ConnectedComponents.surjective_coe c
    rfl
  map_smul' c a := by
    funext q
    obtain ⟨p,rfl⟩ := ConnectedComponents.surjective_coe q
    rfl

/-- The true H⁰ quotient, not only the kernel of a derivative, is the
space of functions on the genuine connected components. -/
def actualGlobalDeRhamZeroEquivComponents :
    ActualGlobalDeRhamZero E M ≃ₗ[ℝ] (ConnectedComponents M → ℝ) :=
  actualGlobalDeRhamZeroEquivCycles.trans actualZeroCocyclesEquivComponentValues

@[simp] theorem actual_global_deRham_zero_equiv_components_apply
    (a : actualGlobalZeroCocycles E M) (x : M) :
    actualGlobalDeRhamZeroEquivComponents (actualGlobalDeRhamZeroClass E M a)
      (ConnectedComponents.mk x) = nativeZeroFormValue a.val x := rfl

@[simp] theorem actual_global_deRham_zero_equiv_components_symm
    (f : ConnectedComponents M → ℝ) :
    (actualGlobalDeRhamZeroEquivComponents (E:=E)).symm f =
      actualGlobalDeRhamZeroClass E M (actualZeroCocycleFromComponentValues f) := rfl

/-- The connected specialization, calibrated by actual evaluation at x. -/
def actualGlobalDeRhamZeroEquivReal [ConnectedSpace M] (x : M) :
    ActualGlobalDeRhamZero E M ≃ₗ[ℝ] ℝ :=
  actualGlobalDeRhamZeroEquivComponents.trans
    { toFun := fun f => f (ConnectedComponents.mk x)
      invFun := fun c _ => c
      left_inv := fun f => funext (fun y => congrArg f (Subsingleton.elim _ y))
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

@[simp] theorem actual_global_deRham_zero_connected_evaluation [ConnectedSpace M]
    (a : actualGlobalZeroCocycles E M) (x : M) :
    actualGlobalDeRhamZeroEquivReal x (actualGlobalDeRhamZeroClass E M a) =
      nativeZeroFormValue a.val x := rfl

#print axioms actual_zero_deRham_manifold_locallyConnected
#print axioms actualZeroCocyclesEquivComponentValues
#print axioms actualGlobalDeRhamZeroEquivComponents
#print axioms actual_global_deRham_zero_equiv_components_apply
#print axioms actual_global_deRham_zero_equiv_components_symm
#print axioms actual_global_deRham_zero_connected_evaluation
end CannasHarness.Smooth.Ch03DeRhamZero
