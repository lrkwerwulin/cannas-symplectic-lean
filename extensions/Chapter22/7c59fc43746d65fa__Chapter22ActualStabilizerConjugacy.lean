import CannasHarness.CodexAIGCSelectedStatements
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Topology.Algebra.Group.Basic

/-! Cannas §22.2, p.135 b004. Act by the supplied *native* action
of diffeomorphisms, and use the exact stabilizers from Definition 22.2. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch22OrbitStabilizer
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
variable (ψ : SmoothAction D G E M)

/-- The native action induces Mathlib's action without replacing its carrier
or smoothness structure. Kept explicit because M can carry another action. -/
@[reducible] def asMulAction : MulAction G M where
  smul := ψ.action
  mul_smul := ψ.mul
  one_smul := ψ.one

theorem hom_stabilizer_conjugate (g : G) (p : M) :
    ψ.stabilizer (ψ.action g p) = (ψ.stabilizer p).map (MulAut.conj g).toMonoidHom := by
  letI := asMulAction ψ
  exact (MulAction.stabilizer_smul_eq_stabilizer_map_conj g p)

theorem stabilizer_conjugate_of_mem_orbit (p q : M) (h : q ∈ ψ.orbit p) :
    ∃ g : G, ψ.action g p = q ∧
      ψ.stabilizer q = (ψ.stabilizer p).map (MulAut.conj g).toMonoidHom := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨g,rfl,hom_stabilizer_conjugate ψ g p⟩

def stabilizerConj (g : G) (p : M) :
    ψ.stabilizer p ≃* ψ.stabilizer (ψ.action g p) :=
  ((MulAut.conj g).subgroupMap (ψ.stabilizer p)).trans
    (MulEquiv.subgroupCongr (hom_stabilizer_conjugate ψ g p).symm)

theorem stabilizerConj_apply (g : G) (p : M) (x : ψ.stabilizer p) :
    (stabilizerConj ψ g p x).val = g * x.val * g⁻¹ := rfl

theorem stabilizerConj_symm_apply (g : G) (p : M) (y : ψ.stabilizer (ψ.action g p)) :
    ((stabilizerConj ψ g p).symm y).val = g⁻¹ * y.val * g := by
  let e := stabilizerConj ψ g p
  have h := stabilizerConj_apply ψ g p (e.symm y)
  rw [show e (e.symm y) = y from e.apply_symm_apply y] at h
  rw [h,mul_assoc g _ g⁻¹,inv_mul_cancel_left,mul_assoc,inv_mul_cancel,mul_one]

/-- The algebraic identification is a homeomorphism for the actual subtype
topologies, even when the stabilizers are not normal or connected. -/
def stabilizerHomeomorph [IsTopologicalGroup G] (g : G) (p : M) :
    ψ.stabilizer p ≃ₜ ψ.stabilizer (ψ.action g p) where
  toEquiv := (stabilizerConj ψ g p).toEquiv
  continuous_toFun := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun x => (stabilizerConj ψ g p x).val)
    simp_rw [stabilizerConj_apply]
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  continuous_invFun := by
    apply IsInducing.subtypeVal.continuous_iff.mpr
    change Continuous (fun y => ((stabilizerConj ψ g p).symm y).val)
    simp_rw [stabilizerConj_symm_apply]
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const

#print axioms hom_stabilizer_conjugate
#print axioms stabilizer_conjugate_of_mem_orbit
#print axioms stabilizerConj_apply
#print axioms stabilizerConj_symm_apply
#print axioms stabilizerHomeomorph
end CannasHarness.Smooth.Ch22OrbitStabilizer
