import Mathlib.LinearAlgebra.Complex.FiniteDimensional

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section

open Function Module
namespace CannasHarness.Smooth.HW08ActualHomogeneous

universe u
variable {V : Type u} [AddCommGroup V] [Module ℝ V]

abbrev RealGL (V : Type u) [AddCommGroup V] [Module ℝ V] := V ≃ₗ[ℝ] V

/-- The original space of all real linear complex structures, without a metric or form. -/
def NativeComplexStructures (V : Type u) [AddCommGroup V] [Module ℝ V] :=
  {J : Module.End ℝ V // J*J=(-1 : Module.End ℝ V)}

abbrev nativeComplexStructureModule (J : NativeComplexStructures V) : Module ℂ V :=
  Module.compHom V (Complex.liftAux J.1 J.2).toRingHom

theorem nativeComplexStructure_smul (J : NativeComplexStructures V) (z : ℂ) (v : V) :
    letI := nativeComplexStructureModule J
    z • v = z.re • v + z.im • J.1 v := by
  letI := nativeComplexStructureModule J
  change (Complex.liftAux J.1 J.2 z) v = _
  rw [Complex.liftAux_apply]
  rfl

theorem nativeComplexStructure_I_smul (J : NativeComplexStructures V) (v : V) :
    letI := nativeComplexStructureModule J
    Complex.I • v=J.1 v := by
  letI := nativeComplexStructureModule J
  rw [nativeComplexStructure_smul J]
  simp

theorem nativeComplexStructure_tower (J : NativeComplexStructures V) :
    letI := nativeComplexStructureModule J
    IsScalarTower ℝ ℂ V := by
  letI := nativeComplexStructureModule J
  constructor
  intro r z v
  let f : ℂ →ₐ[ℝ] Module.End ℝ V := Complex.liftAux J.1 J.2
  change (f (r • z)) v = r • (f z) v
  rw [map_smul]
  rfl

variable [FiniteDimensional ℝ V]

theorem nativeComplexStructure_standard_rep (J : NativeComplexStructures V) :
    ∃ n : ℕ, finrank ℝ V=2*n ∧
      ∃ F : V ≃ₗ[ℝ] (Fin n→ℂ), ∀ v : V, F (J.1 v)=Complex.I • F v := by
  letI := nativeComplexStructureModule J
  letI := nativeComplexStructure_tower J
  letI : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  let F := (Module.finBasis ℂ V).equivFun
  have hN : finrank ℝ V = 2 * finrank ℂ V := by
    rw [← Module.finrank_mul_finrank ℝ ℂ V,Complex.finrank_real_complex]
  refine ⟨finrank ℂ V,hN,F.restrictScalars ℝ,?_⟩
  intro v
  change F (J.1 v)=Complex.I • F v
  rw [←nativeComplexStructure_I_smul J v]
  exact F.map_smul Complex.I v

theorem nativeComplexStructures_conjugacy (J K : NativeComplexStructures V) :
    ∃ A : RealGL V, ∀ v : V, A (J.1 v)=K.1 (A v) := by
  obtain ⟨n,hJn,e,he⟩ := nativeComplexStructure_standard_rep J
  obtain ⟨m,hKm,f,hf⟩ := nativeComplexStructure_standard_rep K
  have hm : m=n := by omega
  subst m
  refine ⟨e.trans f.symm,?_⟩
  intro v
  apply f.injective
  change f (f.symm (e (J.1 v))) = f (K.1 (f.symm (e v)))
  rw [f.apply_symm_apply,he,hf,f.apply_symm_apply]

#print axioms nativeComplexStructure_standard_rep
#print axioms nativeComplexStructures_conjugacy
end CannasHarness.Smooth.HW08ActualHomogeneous
