import CannasHarness.Chapter28ActualNormalStabilizerAction
import Mathlib.GroupTheory.GroupAction.Quotient

/-! The literal associated-space action h.(g,v)=(g h^-1,h.v) of the
ACTUAL full native stabilizer, retaining its original induced topology.
No Lie atlas on H is introduced. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualAssociatedStabilizerAction
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
open CannasHarness.Chapter28ActualNormalStabilizerAction
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable (ψ : SmoothAction D G E M) (p : M) {L N : Submodule ℝ E}
  (C : ActualStabilizerTransverseChart ψ p L N) (V : Set N)
  (hVI : letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
    ∀ h : ↥(ψ.stabilizer p), ∀ v : N, h • v ∈ V ↔ v ∈ V)

@[implicit_reducible]
def associatedAction : MulAction ↥(ψ.stabilizer p) (G × V) := by
  letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
  exact {
    smul h z := (z.1*h.val⁻¹,⟨h • z.2.val,(hVI h z.2.val).mpr z.2.property⟩)
    one_smul z := by
      apply Prod.ext
      · change z.1*(1 : ↥(ψ.stabilizer p)).val⁻¹ = z.1
        simp
      · apply Subtype.ext
        exact one_smul _ z.2.val
    mul_smul h k z := by
      apply Prod.ext
      · change z.1*(h*k).val⁻¹ = (z.1*k.val⁻¹)*h.val⁻¹
        simp only [Subgroup.coe_mul,mul_inv_rev,mul_assoc]
      · apply Subtype.ext
        exact mul_smul h k z.2.val }

omit [CompleteSpace E] in
theorem associatedAction_continuous :
    letI : MulAction ↥(ψ.stabilizer p) (G × V) := associatedAction ψ p C V hVI
    Continuous (fun z : ↥(ψ.stabilizer p) × (G × V) ↦ z.1 • z.2) := by
  letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
  letI : MulAction ↥(ψ.stabilizer p) (G × V) := associatedAction ψ p C V hVI
  have hG : Continuous (fun z : ↥(ψ.stabilizer p) × (G × V) ↦ z.2.1*z.1.val⁻¹) :=
    (continuous_fst.comp continuous_snd).mul ((continuous_subtype_val.comp continuous_fst).inv)
  have hN : Continuous (fun z : ↥(ψ.stabilizer p) × (G × V) ↦ z.1 • z.2.2.val) :=
    (normalAction_continuous ψ p C).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  exact hG.prodMk (hN.subtype_mk _)

omit [CompleteSpace E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G]
  [CompactSpace G] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem associatedAction_orbit_relation (g k : G) (v w : V) :
    letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
    letI : MulAction ↥(ψ.stabilizer p) (G × V) := associatedAction ψ p C V hVI
    MulAction.orbitRel ↥(ψ.stabilizer p) (G × V) (g,v) (k,w) ↔
      ∃ h : ↥(ψ.stabilizer p), g = k*h.val ∧ w.val = h • v.val := by
  letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
  letI : MulAction ↥(ψ.stabilizer p) (G × V) := associatedAction ψ p C V hVI
  rw [MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨h,he⟩
    have hg : k*h.val⁻¹ = g := congrArg Prod.fst he
    have hv : h • w.val = v.val := congrArg (fun z : G × V ↦ z.2.val) he
    refine ⟨h⁻¹,hg.symm,?_⟩
    have hh := congrArg (fun z : N ↦ h⁻¹ • z) hv
    simpa only [inv_smul_smul] using hh
  · rintro ⟨h,hg,hw⟩
    refine ⟨h⁻¹,?_⟩
    apply Prod.ext
    · change k*(h⁻¹).val⁻¹ = g
      simpa only [Subgroup.coe_inv,inv_inv] using hg.symm
    · apply Subtype.ext
      change h⁻¹ • w.val = v.val
      rw [hw,inv_smul_smul]

end CannasHarness.Chapter28ActualAssociatedStabilizerAction
