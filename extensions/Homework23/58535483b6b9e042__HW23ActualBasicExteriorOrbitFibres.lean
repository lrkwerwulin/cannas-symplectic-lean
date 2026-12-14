import CannasHarness.HW23BasicExteriorFibreFactor
import CannasHarness.HW23ActualFreeCircleQuotientDifferential

/-! Fibre descent on the *actual* orbit relation. Right inverses are
constructed from the native quotient differential and are eliminated
from the local formula: every local section gives that same value. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 22000
noncomputable section
open Set Function Topology TopologicalSpace Manifold ExteriorAlgebra
open scoped ContDiff Manifold
namespace CannasHarness.HW23

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M] [ContinuousConstSMul Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)
local notation "Q" => Quotient (MulAction.orbitRel Circle M)
local notation "B" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
local notation "IB" => 𝓘(ℝ,B)
local notation "Forms" => invariantForms IM M
local notation "Pure" => formDegree IM M Forms
local notation "π" => hw23ActualCircleOrbitClass (M:=M)

def hw23OriginalHorizontal {n : ℕ} (a : Pure n) : Prop :=
  ∀ (p : M) (u : Fin n → E) (i : Fin n), u i = circleOrbitField IM M p →
    evaluateExteriorTuple n u (a.val.val p) = 0

omit [ContinuousConstSMul Circle M] [T2Space M] in
theorem hw23OriginalHorizontal_iff_insert {n : ℕ} (a : Pure (n+1)) :
    hw23OriginalHorizontal a ↔
      ∀ p, fibreInsert (evalVector (E:=E) (circleOrbitField IM M p)) (a.val.val p) = 0 := by
  constructor
  · intro h p
    have hx := fibreInsert_degree (evalVector (E:=E) (circleOrbitField IM M p)) (a.property p)
    rw [Nat.add_sub_cancel] at hx
    apply evaluateExteriorTuple_separates (E:=E) modelFrame modelCoframe modelCoframe_resolution
      hx (Submodule.zero_mem _)
    intro u
    have hk := h p (Fin.cons (circleOrbitField IM M p) u) 0 (Fin.cons_zero _ _)
    simpa only [evaluateExteriorTuple,Fin.tail_cons,Fin.cons_zero,
      ← evaluateExteriorTupleLinear_apply,map_zero] using hk
  · intro h p u i hi
    let A := exteriorTupleAlternating (E:=E) (n+1) (a.val.val p)
    have h0 (v : Fin (n+1) → E) (hv : v 0 = circleOrbitField IM M p) : A v = 0 := by
      change evaluateExteriorTuple n (Fin.tail v)
        (fibreInsert (evalVector (v 0)) (a.val.val p)) = 0
      rw [hv,h p,←evaluateExteriorTupleLinear_apply,map_zero]
    change A u = 0
    by_cases hi0 : i = 0
    · exact h0 u (hi0 ▸ hi)
    · have hz := h0 (u ∘ Equiv.swap 0 i) (by simpa using hi)
      rwa [A.map_swap u (Ne.symm hi0),neg_eq_zero] at hz

abbrev hw23OriginalOrbitD
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (p : M) : E →ₗ[ℝ] B :=
  letI := hw23ActualFreeCircleOrbitChartedSpace act free
  (mfderiv IM IB π p).toLinearMap

theorem hw23OriginalOrbitD_surjective
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (p : M) :
    Surjective (hw23OriginalOrbitD act free p) :=
  (hw23ActualFreeCircleProjectionDifferential act free p).1

theorem hw23OriginalOrbitD_rotation
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (g : Circle) (p : M) :
    (hw23OriginalOrbitD act free (g • p)).comp
      (mfderiv IM IM (fun q : M => g • q) p).toLinearMap = hw23OriginalOrbitD act free p := by
  letI := hw23ActualFreeCircleOrbitChartedSpace act free
  let hπ := hw23ActualCircleOrbitProjectionSmooth act free
  let t : M → M := fun q => g • q
  have ht : ContMDiff IM IM ∞ t := act.comp (contMDiff_const.prodMk contMDiff_id)
  have hx : π ∘ t = π := funext (hw23ActualCircleOrbitClass_smul g)
  have hh := mfderiv_comp (x:=p) (f:=t) (g:=π) (hπ.mdifferentiableAt (by simp))
    (ht.mdifferentiableAt (by simp))
  rw [hx] at hh
  exact congrArg ContinuousLinearMap.toLinearMap hh.symm

def hw23OriginalBasicFibre
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (a : Pure n) (p : M) : EA (Module.Dual ℝ B) :=
  let d := hw23OriginalOrbitD act free p
  let r := Classical.choose (d.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hw23OriginalOrbitD_surjective act free p)))
  ExteriorAlgebra.map r.dualMap (a.val.val p)

theorem hw23OriginalBasicFibre_degree
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (a : Pure n) (p : M) :
    hw23OriginalBasicFibre act free a p ∈ ⋀[ℝ]^n (Module.Dual ℝ B) :=
  exteriorMap_homogeneous _ (a.property p)

theorem hw23OriginalBasicFibre_pull
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (a : Pure n) (hor : hw23OriginalHorizontal a) (p : M) :
    ExteriorAlgebra.map (hw23OriginalOrbitD act free p).dualMap
      (hw23OriginalBasicFibre act free a p) = a.val.val p := by
  let d := hw23OriginalOrbitD act free p
  let hR := d.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hw23OriginalOrbitD_surjective act free p))
  let r := Classical.choose hR
  have hr : ∀ x, d (r x) = x := fun x =>
    congrArg (fun L : B →ₗ[ℝ] B => L x) (Classical.choose_spec hR)
  change ExteriorAlgebra.map d.dualMap (ExteriorAlgebra.map r.dualMap (a.val.val p)) = a.val.val p
  apply hw23ExteriorFibreFactor d r hr _ (a.property p)
  intro u i hi
  have hk : d.ker = ℝ ∙ circleOrbitField IM M p :=
    (hw23ActualFreeCircleProjectionDifferential act free p).2
  have hmem : u i ∈ d.ker := hi
  rw [hk] at hmem
  exact hw23ExteriorTuple_annihilates_span (hor p) hmem

theorem hw23OriginalBasicFibre_invariant
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (a : Pure n) (hor : hw23OriginalHorizontal a) (g : Circle) (p : M) :
    hw23OriginalBasicFibre act free a (g • p) = hw23OriginalBasicFibre act free a p := by
  let d := hw23OriginalOrbitD act free p
  let d' := hw23OriginalOrbitD act free (g • p)
  let L := (mfderiv IM IM (fun q : M => g • q) p).toLinearMap
  apply hw23ExteriorFibrePull_injective d (hw23OriginalOrbitD_surjective act free p)
    (hw23OriginalBasicFibre_degree act free a (g • p)) (hw23OriginalBasicFibre_degree act free a p)
  rw [hw23OriginalBasicFibre_pull act free a hor p]
  have h := hw23OriginalBasicFibre_pull act free a hor (g • p)
  have he := congrArg (rotationPull IM M g p) h
  change ExteriorAlgebra.map L.dualMap (ExteriorAlgebra.map d'.dualMap _) =
    rotationPull IM M g p (a.val.val (g • p)) at he
  have hInv := a.val.property.2 g p
  change rotationPull IM M g p (a.val.val (g • p)) = a.val.val p at hInv
  rw [hInv] at he
  have hcomp : d'.comp L = d := hw23OriginalOrbitD_rotation act free g p
  change (ExteriorAlgebra.map L.dualMap |>.comp (ExteriorAlgebra.map d'.dualMap)) _ = _ at he
  simpa only [ExteriorAlgebra.map_comp_map,LinearMap.dualMap_comp_dualMap,hcomp] using he

def hw23OriginalBasicFibre_descend
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (a : Pure n) (hor : hw23OriginalHorizontal a) : Q → EA (Module.Dual ℝ B) :=
  Quotient.lift (hw23OriginalBasicFibre act free a) (fun x y h => by
    obtain ⟨g,hg⟩ := h
    change g • y = x at hg
    exact (congrArg (hw23OriginalBasicFibre act free a) hg.symm).trans
      (hw23OriginalBasicFibre_invariant act free a hor g y))

theorem hw23OriginalBasicFibre_descend_pull
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (a : Pure n) (hor : hw23OriginalHorizontal a) (p : M) :
    ExteriorAlgebra.map (hw23OriginalOrbitD act free p).dualMap
      (hw23OriginalBasicFibre_descend act free a hor (π p)) = a.val.val p :=
  hw23OriginalBasicFibre_pull act free a hor p

theorem hw23OriginalBasicFibre_descend_degree
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (a : Pure n) (hor : hw23OriginalHorizontal a) (x : Q) :
    hw23OriginalBasicFibre_descend act free a hor x ∈ ⋀[ℝ]^n (Module.Dual ℝ B) := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep x
  exact hw23OriginalBasicFibre_degree act free a p

theorem hw23OriginalBasicFibre_descend_unique
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (a : Pure n) (hor : hw23OriginalHorizontal a) (b : Q → EA (Module.Dual ℝ B))
    (hb : ∀ x, b x ∈ ⋀[ℝ]^n (Module.Dual ℝ B))
    (hp : ∀ p, ExteriorAlgebra.map (hw23OriginalOrbitD act free p).dualMap (b (π p)) = a.val.val p) :
    b = hw23OriginalBasicFibre_descend act free a hor := by
  funext x
  obtain ⟨p,rfl⟩ := Quotient.exists_rep x
  exact hw23ExteriorFibrePull_injective _ (hw23OriginalOrbitD_surjective act free p) (hb _)
    (hw23OriginalBasicFibre_descend_degree act free a hor _)
    ((hp p).trans (hw23OriginalBasicFibre_descend_pull act free a hor p).symm)

#print axioms hw23OriginalHorizontal_iff_insert
#print axioms hw23OriginalOrbitD_surjective
#print axioms hw23OriginalOrbitD_rotation
#print axioms hw23OriginalBasicFibre_degree
#print axioms hw23OriginalBasicFibre_pull
#print axioms hw23OriginalBasicFibre_invariant
#print axioms hw23OriginalBasicFibre_descend_pull
#print axioms hw23OriginalBasicFibre_descend_degree
#print axioms hw23OriginalBasicFibre_descend_unique

end CannasHarness.HW23
