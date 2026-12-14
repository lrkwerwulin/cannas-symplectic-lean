import CannasHarness.HW23ActualFreeCirclePrincipalAtlas
import CannasHarness.HW23ScalarExteriorDerivative

/-! Actual basic forms in degree zero on the literal free circle
quotient. Smoothness is checked against the exact principal sections,
not imposed on a formal descended scalar. The genuine exact derivative
of the descended scalar pulls back to the original actual covector. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 930000
set_option synthInstance.maxHeartbeats 20000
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
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Q" => Quotient (MulAction.orbitRel Circle M)
local notation "B" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
local notation "IB" => 𝓘(ℝ,B)

def hw23OrbitDescendScalar (f : M → ℝ) (inv : ∀ (g : Circle) p, f (g • p) = f p) : Q → ℝ :=
  Quotient.lift f (fun x y h => by
    obtain ⟨a,ha⟩ := h
    change a • y = x at ha
    exact (congrArg f ha.symm).trans (inv a y))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [ContinuousConstSMul Circle M] [IsManifold IM ∞ M] [T2Space M] in
theorem hw23OrbitDescendScalar_val (f : M → ℝ) (inv : ∀ (g : Circle) p, f (g • p) = f p) (x : M) :
    hw23OrbitDescendScalar f inv (hw23ActualCircleOrbitClass x) = f x := rfl

theorem hw23OrbitDescendScalar_smooth
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (f : M → ℝ) (hf : ContMDiff IM IR ∞ f) (inv : ∀ (g : Circle) p, f (g • p) = f p) :
    letI := hw23ActualFreeCircleOrbitChartedSpace act free
    ContMDiff IB IR ∞ (hw23OrbitDescendScalar f inv) := by
  letI := hw23ActualFreeCircleOrbitChartedSpace act free
  letI := hw23ActualFreeCircleOrbitIsManifold act free
  intro x
  obtain ⟨⟨p,W⟩,hx⟩ := hw23ActualCircleCover act free x
  have hx' : x ∈ W.orbitOpen := by
    change x ∈ range W.orbitAnchor
    rwa [W.quotientChart_source] at hx
  have hW : W.quotientChart ∈ atlas B Q := by
    change W.quotientChart ∈ range (fun U : Σ p : M, ActualStockFreeCircleWindow (E:=E) p => U.2.quotientChart)
    exact ⟨⟨p,W⟩,rfl⟩
  let S : W.orbitOpen → M := fun q => (W.principalProduct hW (1,q)).val
  have hS : ContMDiff IB IM ∞ S := W.principalProduct_smoothSection hW
  have he (q : W.orbitOpen) : hw23OrbitDescendScalar f inv q.val = f (S q) :=
    (congrArg (hw23OrbitDescendScalar f inv) (W.principalProduct_base hW 1 q)).symm.trans
      (hw23OrbitDescendScalar_val f inv (S q))
  let y : W.orbitOpen := ⟨x,hx'⟩
  apply (contMDiffAt_subtype_iff (x:=y)).mp
  exact ((hf.comp hS).contMDiffAt (x:=y)).congr_of_eventuallyEq (Filter.Eventually.of_forall he)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [ContinuousConstSMul Circle M] [IsManifold IM ∞ M] [T2Space M] in
theorem hw23OrbitScalarPullback_injective :
    Injective (fun f : Q → ℝ => f ∘ (hw23ActualCircleOrbitClass (M:=M))) := by
  intro f g h
  funext x
  obtain ⟨p,hp⟩ := Quotient.exists_rep x
  exact hp ▸ congrFun h p

theorem hw23OriginalBasicZero_unique
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (a : invariantZero IM M) :
    letI := hw23ActualFreeCircleOrbitChartedSpace act free
    ∃! f : Q → ℝ, ContMDiff IB IR ∞ f ∧
      f ∘ hw23ActualCircleOrbitClass = scalarFunction IM M a := by
  letI := hw23ActualFreeCircleOrbitChartedSpace act free
  let g := scalarFunction IM M a
  let inv := scalarFunction_invariant IM M a
  refine ⟨hw23OrbitDescendScalar g inv,
    ⟨hw23OrbitDescendScalar_smooth act free g (scalarFunction_smooth IM M a) inv,rfl⟩,?_⟩
  intro h hh
  exact hw23OrbitScalarPullback_injective hh.2

def hw23OriginalBasicZero_pullback
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (f : Q → ℝ) (hf : letI := hw23ActualFreeCircleOrbitChartedSpace act free
      ContMDiff IB IR ∞ f) : invariantZero IM M := by
  letI := hw23ActualFreeCircleOrbitChartedSpace act free
  let g := f ∘ (hw23ActualCircleOrbitClass (M:=M))
  let s : Sections IM M := fun p => algebraMap ℝ _ (g p)
  have hg : ContMDiff IM IR ∞ g := hf.comp (hw23ActualCircleOrbitProjectionSmooth act free)
  refine ⟨⟨s,?_,?_⟩,?_⟩
  · intro p
    exact Algebra.subset_adjoin (Or.inr (Or.inl ⟨g,univ,Filter.univ_mem,hg.contMDiffOn,rfl⟩))
  · intro a p
    have hInv : g (a • p) = g p := congrArg f (hw23ActualCircleOrbitClass_smul a p)
    change rotationPull IM M a p (algebraMap ℝ _ (g (a • p))) = algebraMap ℝ _ (g p)
    rw [(rotationPull IM M a p).commutes,hInv]
  · intro p
    change algebraMap ℝ _ (g p) ∈ ⋀[ℝ]^0 _
    unfold exteriorPower
    rw [pow_zero]
    exact Submodule.mem_one.mpr ⟨g p,rfl⟩

theorem hw23OriginalBasicZero_pullback_val
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (f : Q → ℝ) (hf : letI := hw23ActualFreeCircleOrbitChartedSpace act free
      ContMDiff IB IR ∞ f) (p : M) :
    scalarFunction IM M (hw23OriginalBasicZero_pullback act free f hf) p =
      f (hw23ActualCircleOrbitClass p) :=
  ExteriorAlgebra.algebraMap_leftInverse _ _

theorem hw23OriginalBasicZero_exactCovector
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (a : invariantZero IM M) (p : M) :
    letI := hw23ActualFreeCircleOrbitChartedSpace act free
    let g := hw23OrbitDescendScalar (scalarFunction IM M a) (scalarFunction_invariant IM M a)
    mfderiv IM IR (scalarFunction IM M a) p =
      (mfderiv IB IR g (hw23ActualCircleOrbitClass p)).comp
        (mfderiv IM IB (hw23ActualCircleOrbitClass (M:=M)) p) := by
  letI := hw23ActualFreeCircleOrbitChartedSpace act free
  let f := scalarFunction IM M a
  let inv := scalarFunction_invariant IM M a
  let g := hw23OrbitDescendScalar f inv
  have hg : ContMDiff IB IR ∞ g :=
    hw23OrbitDescendScalar_smooth act free f (scalarFunction_smooth IM M a) inv
  have hπ : ContMDiff IM IB ∞ (hw23ActualCircleOrbitClass (M:=M)) :=
    hw23ActualCircleOrbitProjectionSmooth act free
  exact mfderiv_comp p (hg.mdifferentiableAt (by simp)) (hπ.mdifferentiableAt (by simp))

#print axioms hw23OrbitDescendScalar_val
#print axioms hw23OrbitDescendScalar_smooth
#print axioms hw23OrbitScalarPullback_injective
#print axioms hw23OriginalBasicZero_unique
#print axioms hw23OriginalBasicZero_pullback_val
#print axioms hw23OriginalBasicZero_exactCovector

end CannasHarness.HW23
