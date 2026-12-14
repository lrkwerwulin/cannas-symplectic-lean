import CannasHarness.Chapter12HW08ActualComplexLocalConjugacy
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Dimension.Free

/-! The genuine quotient topology in Cannas Homework 8 #1, complex
half. Algebraic transitivity is necessary support, as is identification
of the true complex-linear stabilizer. The new part is the operator-local
formula for the inverse and its continuity in the actual quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
noncomputable section
open Set Filter Function Topology Module
open scoped Pointwise

namespace CannasHarness.Smooth.Ch12HW08ComplexTopology
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_complex_linear_square (J : ActualComplexStructure E) :
    J.1.toLinearMap*J.1.toLinearMap=(-1:Module.End ℝ E) := by
  apply LinearMap.ext
  intro v
  exact congrArg (fun F : ActualEnd E => F v) J.2

abbrev actualComplexModule (J : ActualComplexStructure E) : Module ℂ E :=
  Module.compHom E (Complex.liftAux J.1.toLinearMap (actual_complex_linear_square J)).toRingHom

theorem actual_complex_module_smul (J : ActualComplexStructure E) (z : ℂ) (v : E) :
    letI := actualComplexModule J
    z • v = z.re • v + z.im • J.1 v := by
  letI := actualComplexModule J
  change (Complex.liftAux J.1.toLinearMap (actual_complex_linear_square J) z) v=_
  rw [Complex.liftAux_apply]
  rfl

theorem actual_complex_module_i (J : ActualComplexStructure E) (v : E) :
    letI := actualComplexModule J
    Complex.I • v=J.1 v := by
  letI := actualComplexModule J
  rw [actual_complex_module_smul J]
  simp

theorem actual_complex_module_tower (J : ActualComplexStructure E) :
    letI := actualComplexModule J
    IsScalarTower ℝ ℂ E := by
  letI := actualComplexModule J
  constructor
  intro r z v
  let f : ℂ →ₐ[ℝ] Module.End ℝ E :=
    Complex.liftAux J.1.toLinearMap (actual_complex_linear_square J)
  change (f (r • z)) v = r • (f z) v
  rw [map_smul]
  rfl

def actualComplexTopologicalStabilizer (J : ActualComplexStructure E) : Subgroup (ActualGL E) :=
  MulAction.stabilizer (ActualGL E) J

theorem actual_complex_topological_stabilizer_iff
    (J : ActualComplexStructure E) (A : ActualGL E) :
    A ∈ actualComplexTopologicalStabilizer J ↔
      ∀ v : E, (A:ActualEnd E) (J.1 v)=J.1 ((A:ActualEnd E) v) := by
  change A • J=J ↔ _
  rw [actual_complex_unit_conjugation_iff_intertwines]
  constructor
  · intro h v
    exact congrArg (fun f : ActualEnd E => f v) h
  · intro h
    exact ContinuousLinearMap.ext (fun v => h v)

theorem actual_complex_topological_stabilizer_is_actual_complex_gl
    (J : ActualComplexStructure E) (A : ActualGL E) :
    letI := actualComplexModule J
    A ∈ actualComplexTopologicalStabilizer J ↔
      ∃ B : E ≃ₗ[ℂ] E, ∀ v : E, B v=(A:ActualEnd E) v := by
  letI := actualComplexModule J
  rw [actual_complex_topological_stabilizer_iff]
  constructor
  · intro h
    let L : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit A
    let B : E ≃ₗ[ℂ] E := {
      toFun := L
      invFun := L.symm
      left_inv := L.left_inv
      right_inv := L.right_inv
      map_add' := L.map_add
      map_smul' := by
        intro z v
        rw [RingHom.id_apply]
        change (A:ActualEnd E) (z • v)=z • ((A:ActualEnd E) v)
        rw [actual_complex_module_smul J,actual_complex_module_smul J,
          map_add,map_smul,map_smul,h v] }
    exact ⟨B,fun _ => rfl⟩
  · rintro ⟨B,hB⟩ v
    have h := B.map_smul Complex.I v
    simpa only [actual_complex_module_i J,hB] using h

theorem actual_complex_topological_stabilizer_closed (J : ActualComplexStructure E) :
    IsClosed (actualComplexTopologicalStabilizer J : Set (ActualGL E)) := by
  have h : Continuous (fun A : ActualGL E =>
      ((A:ActualEnd E)*J.1,J.1*(A:ActualEnd E))) :=
    (Units.continuous_val.mul continuous_const).prodMk
      (continuous_const.mul Units.continuous_val)
  have e : (actualComplexTopologicalStabilizer J : Set (ActualGL E)) =
      {A : ActualGL E | (A:ActualEnd E)*J.1=J.1*(A:ActualEnd E)} := by
    ext A
    exact actual_complex_unit_conjugation_iff_intertwines A J J
  rw [e]
  exact isClosed_eq h.fst h.snd

section Finite
variable [FiniteDimensional ℝ E]

local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem actual_complex_gl_lifts_to_unique_stabilizer (J : ActualComplexStructure E) :
    letI := actualComplexModule J
    ∀ B : E ≃ₗ[ℂ] E, ∃! A : ActualGL E, A ∈ actualComplexTopologicalStabilizer J ∧
      ∀ v : E, (A:ActualEnd E) v=B v := by
  letI := actualComplexModule J
  letI := actual_complex_module_tower J
  intro B
  let A : ActualGL E := (B.restrictScalars ℝ).toContinuousLinearEquiv.toUnit
  have h (v : E) : (A:ActualEnd E) v=B v := rfl
  have hMem : A ∈ actualComplexTopologicalStabilizer J :=
    (actual_complex_topological_stabilizer_is_actual_complex_gl J A).2
      ⟨B,fun v => (h v).symm⟩
  refine ⟨A,⟨hMem,h⟩,?_⟩
  intro C hC
  apply Units.ext
  exact ContinuousLinearMap.ext (fun v => (hC.2 v).trans (h v).symm)


theorem actual_complex_standard_basis_support (J : ActualComplexStructure E) :
    ∃ n : ℕ, finrank ℝ E=2*n ∧
      ∃ F : E ≃ₗ[ℝ] (Fin n → ℂ), ∀ v : E, F (J.1 v)=Complex.I • F v := by
  letI := actualComplexModule J
  letI := actual_complex_module_tower J
  letI : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  have hr : finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI,Fintype.card_fin]
  have h := Module.finrank_mul_finrank ℝ ℂ E
  rw [hr] at h
  let F := (Module.finBasis ℂ E).equivFun
  refine ⟨finrank ℂ E,h.symm,F.restrictScalars ℝ,?_⟩
  intro v
  change F (J.1 v)=Complex.I • F v
  rw [← actual_complex_module_i J]
  exact F.map_smul Complex.I v

theorem actual_complex_operator_transitivity_support (J K : ActualComplexStructure E) :
    ∃ A : ActualGL E, A • J=K := by
  obtain ⟨n,hN,F,hF⟩ := actual_complex_standard_basis_support J
  obtain ⟨m,hM,G,hG⟩ := actual_complex_standard_basis_support K
  have e : m=n := by omega
  subst m
  let L : E ≃ₗ[ℝ] E := F.trans G.symm
  let A : ActualGL E := L.toContinuousLinearEquiv.toUnit
  refine ⟨A,(actual_complex_unit_conjugation_iff_intertwines A J K).2 ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  change L (J.1 v)=K.1 (L v)
  apply G.injective
  change G (G.symm (F (J.1 v)))=G (K.1 (G.symm (F v)))
  rw [G.apply_symm_apply,hF,hG,G.apply_symm_apply]

abbrev ActualComplexOrbitQuotient (J : ActualComplexStructure E) :=
  (ActualGL E) ⧸ actualComplexTopologicalStabilizer J

def actualComplexOrbitEquiv (J : ActualComplexStructure E) :
    ActualComplexOrbitQuotient J ≃ ActualComplexStructure E :=
  (MulAction.orbitEquivQuotientStabilizer (ActualGL E) J).symm.trans
    ⟨Subtype.val,fun K => ⟨K,actual_complex_operator_transitivity_support J K⟩,
      fun _ => rfl,fun _ => rfl⟩

theorem actual_complex_orbit_equiv_literal
    (J : ActualComplexStructure E) (A : ActualGL E) :
    actualComplexOrbitEquiv J (QuotientGroup.mk A)=A • J := by
  exact MulAction.orbitEquivQuotientStabilizer_symm_apply (ActualGL E) J A

theorem actual_complex_orbit_equiv_continuous (J : ActualComplexStructure E) :
    Continuous (actualComplexOrbitEquiv J) := by
  apply (QuotientGroup.isQuotientMap_mk (actualComplexTopologicalStabilizer J)).continuous_iff.mpr
  have eq : (actualComplexOrbitEquiv J : ActualComplexOrbitQuotient J → ActualComplexStructure E) ∘
      QuotientGroup.mk = fun A : ActualGL E => A • J :=
    funext (actual_complex_orbit_equiv_literal J)
  rw [eq]
  exact actual_complex_unit_conjugation_joint_continuous.comp (continuous_id.prodMk continuous_const)

theorem actual_complex_orbit_equiv_inverse_continuous (J : ActualComplexStructure E) :
    Continuous (actualComplexOrbitEquiv J).symm := by
  apply continuous_iff_continuousAt.2
  intro K
  obtain ⟨A,hA⟩ := actual_complex_operator_transitivity_support J K
  let W := actualComplexConjugacyWindow K
  let s : W → ActualComplexOrbitQuotient J :=
    fun V => QuotientGroup.mk (actualComplexLocalSection K V * A)
  have hs : Continuous s :=
    QuotientGroup.continuous_mk.comp ((actual_complex_local_section_continuous K).mul continuous_const)
  have he : W.restrict ⇑(actualComplexOrbitEquiv J).symm=s := by
    funext V
    apply (actualComplexOrbitEquiv J).injective
    change actualComplexOrbitEquiv J ((actualComplexOrbitEquiv J).symm V.1) =
      actualComplexOrbitEquiv J (QuotientGroup.mk (actualComplexLocalSection K V * A))
    rw [Equiv.apply_symm_apply,actual_complex_orbit_equiv_literal,mul_smul,hA,
      actual_complex_local_section_exact]
  have hn : W ∈ 𝓝 K :=
    (actual_complex_conjugacy_window_open K).mem_nhds (actual_complex_conjugacy_window_center K)
  have hc : ContinuousOn (actualComplexOrbitEquiv J).symm W :=
    continuousOn_iff_continuous_restrict.2 (he.symm ▸ hs)
  exact hc.continuousAt hn

/-- The original complex homogeneous space with its genuine quotient topology. -/
def actualComplexOrbitHomeomorph (J : ActualComplexStructure E) :
    ActualComplexOrbitQuotient J ≃ₜ ActualComplexStructure E where
  toEquiv := actualComplexOrbitEquiv J
  continuous_toFun := actual_complex_orbit_equiv_continuous J
  continuous_invFun := actual_complex_orbit_equiv_inverse_continuous J

theorem actual_complex_orbit_homeomorph_exact
    (J : ActualComplexStructure E) (A : ActualGL E) (v : E) :
    (actualComplexOrbitHomeomorph J (QuotientGroup.mk A)).1 v =
      (A:ActualEnd E) (J.1 ((↑A⁻¹:ActualEnd E) v)) := by
  change (actualComplexOrbitEquiv J (QuotientGroup.mk A)).1 v=_
  rw [actual_complex_orbit_equiv_literal]
  rfl

end Finite

#print axioms actual_complex_topological_stabilizer_is_actual_complex_gl
#print axioms actual_complex_topological_stabilizer_closed
#print axioms actual_complex_gl_lifts_to_unique_stabilizer
#print axioms actual_complex_operator_transitivity_support
#print axioms actual_complex_orbit_equiv_inverse_continuous
#print axioms actualComplexOrbitHomeomorph
#print axioms actual_complex_orbit_homeomorph_exact
end CannasHarness.Smooth.Ch12HW08ComplexTopology
