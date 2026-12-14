import CannasHarness.HW23ActualFreeOrbitHaarConnection

/-! The literal complement of the full fixed-point set of the original
circle action, with its actual open-submanifold charts and induced action.
No endpoint, isotropy-freeness or local-freeness hypothesis is supplied. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 70000
noncomputable section
open Set Function Topology Manifold Bundle TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.HW23
open Smooth

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [MulAction Circle M]
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IM" => 𝓘(ℝ,E)
local notation "X" => circleOrbitField IM M

def hw23ActualBookMovingOpen (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) : Opens M where
  carrier := (MulAction.fixedPoints Circle M)ᶜ
  is_open' := by
    have he : MulAction.fixedPoints Circle M = ⋂ g : Circle, {p : M | g • p = p} := by
      ext p
      simp only [MulAction.mem_fixedPoints,Set.mem_iInter,Set.mem_setOf_eq]
    rw [he]
    exact (isClosed_iInter (fun g =>
      isClosed_eq (hw23StockCircle_element_smooth h g).continuous continuous_id)).isOpen_compl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem hw23ActualBookMovingOpen_iff (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (p : M) :
    p ∈ hw23ActualBookMovingOpen h ↔ ∃ g : Circle, g • p ≠ p := by
  change (¬ ∀ g : Circle, g • p = p) ↔ _
  exact not_forall

omit [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
/-- The converse only: the existing implication from zero generator to
actual fixedness is used unchanged in the next criterion. -/
theorem hw23ActualRadianOrbitField_fixed_zero (p : M) (hp : ∀ g : Circle, g • p = p) :
    X p = 0 := by
  let D (f : ℝ → M) : ℝ →L[ℝ] E := mfderiv IR IM f 0
  have hconst : (fun t : ℝ => Circle.exp t • p) = fun _ => p := funext fun t => hp _
  have hz : D (fun _ => p) = 0 := mfderiv_const
  exact congrArg (fun L : ℝ →L[ℝ] E => L 1) ((congrArg D hconst).trans hz)

theorem hw23ActualBookMovingOpen_iff_orbitField_ne_zero (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (p : M) :
    p ∈ hw23ActualBookMovingOpen h ↔ X p ≠ 0 := by
  rw [hw23ActualBookMovingOpen_iff]
  constructor
  · rintro ⟨g,hg⟩ hzero
    exact hg (hw23ActualRadianOrbitField_zero_fixes h p hzero g)
  · intro hn
    apply not_forall.mp
    exact fun hf => hn (hw23ActualRadianOrbitField_fixed_zero p hf)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem hw23ActualBookMovingOpen_smul_mem (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (g : Circle) (p : hw23ActualBookMovingOpen h) :
    g • (p : M) ∈ hw23ActualBookMovingOpen h := by
  obtain ⟨z,hz⟩ := (hw23ActualBookMovingOpen_iff h (p : M)).mp p.property
  refine (hw23ActualBookMovingOpen_iff h _).mpr ⟨z,?_⟩
  intro hf
  apply hz
  apply MulAction.injective g
  change g • (z • (p : M)) = g • (p : M)
  rwa [← mul_smul,mul_comm g z,mul_smul]

/-- Action on exactly the original nonfixed open submanifold; no point
is removed merely because it has a proper nontrivial stabilizer. -/
scoped instance hw23ActualBookMovingMulAction (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) : MulAction Circle (hw23ActualBookMovingOpen h) where
  smul g p := ⟨g • (p : M), hw23ActualBookMovingOpen_smul_mem h g p⟩
  one_smul p := Subtype.ext (one_smul Circle (p : M))
  mul_smul g k p := Subtype.ext (mul_smul g k (p : M))

open scoped CannasHarness.HW23

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem hw23ActualBookMoving_smul_val (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) (g : Circle) (p : hw23ActualBookMovingOpen h) :
    ((g • p : hw23ActualBookMovingOpen h) : M) = g • (p : M) := rfl

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem hw23ActualBookMoving_action_smooth (h : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2)) :
    let U := hw23ActualBookMovingOpen h
    ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × U => gp.1 • gp.2) := by
  dsimp only
  let U := hw23ActualBookMovingOpen h
  let a : Circle × U → U := fun w => w.1 • w.2
  have ha : ContMDiff ((IC).prod IM) IM ∞ ((Subtype.val : U → M) ∘ a) :=
    h.comp (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd))
  exact (ContMDiff.subtypeVal_comp_iff U a).mp ha

#print axioms hw23ActualBookMovingOpen_iff
#print axioms hw23ActualRadianOrbitField_fixed_zero
#print axioms hw23ActualBookMovingOpen_iff_orbitField_ne_zero
#print axioms hw23ActualBookMovingOpen_smul_mem
#print axioms hw23ActualBookMoving_smul_val
#print axioms hw23ActualBookMoving_action_smooth
end CannasHarness.HW23
