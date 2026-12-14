import CannasHarness.HW23ActualBasicExteriorOrbitFibres
import CannasHarness.HW23NativeExteriorPullbackGerm

/-! The descended original homogeneous basic form is genuinely smooth
on the existing quotient atlas. Its local formula is the literal
pullback by every smooth local section, hence agrees on actual overlaps. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 24000
noncomputable section
open Set Function Topology TopologicalSpace Manifold ExteriorAlgebra Filter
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

theorem hw23OriginalBasicFibre_localSection
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (a : Pure n) (hor : hw23OriginalHorizontal a)
    {U : Set Q} (hU : IsOpen U) {s : Q → M}
    (hs : letI := hw23ActualFreeCircleOrbitChartedSpace act free
      ContMDiffOn IB IM ∞ s U)
    (hsec : ∀ q ∈ U, π (s q) = q) {q : Q} (hq : q ∈ U) :
    letI := hw23ActualFreeCircleOrbitChartedSpace act free
    hw23OriginalBasicFibre_descend act free a hor q = hw23ActualExteriorPullback (E:=B) (F:=E) s a.val.val q := by
  letI := hw23ActualFreeCircleOrbitChartedSpace act free
  let b := hw23OriginalBasicFibre_descend act free a hor
  let d := hw23OriginalOrbitD act free (s q)
  let r := (mfderiv IB IM s q).toLinearMap
  have heq : π ∘ s =ᶠ[𝓝 q] id :=
    Filter.mem_of_superset (hU.mem_nhds hq) (fun x hx => hsec x hx)
  have hπ := hw23ActualCircleOrbitProjectionSmooth act free
  have hD := mfderiv_comp q (hπ.mdifferentiableAt (by simp))
    ((hs.contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp))
  rw [heq.mfderiv_eq (I:=IB) (I':=IB),mfderiv_id] at hD
  have hDr : d.comp r = LinearMap.id :=
    congrArg ContinuousLinearMap.toLinearMap hD.symm
  have hb : ExteriorAlgebra.map d.dualMap (b q) = a.val.val (s q) := by
    have h := hw23OriginalBasicFibre_descend_pull act free a hor (s q)
    change ExteriorAlgebra.map d.dualMap (b (π (s q))) = _ at h
    rwa [hsec q hq] at h
  change b q = ExteriorAlgebra.map r.dualMap (a.val.val (s q))
  rw [←hb]
  change b q = (ExteriorAlgebra.map r.dualMap |>.comp (ExteriorAlgebra.map d.dualMap)) (b q)
  simp only [ExteriorAlgebra.map_comp_map,LinearMap.dualMap_comp_dualMap,hDr,
    LinearMap.dualMap_id,ExteriorAlgebra.map_id,AlgHom.id_apply]

theorem hw23OriginalBasicFibre_sectionOverlap
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (a : Pure n) (hor : hw23OriginalHorizontal a)
    {U V : Set Q} (hU : IsOpen U) (hV : IsOpen V) {s t : Q → M}
    (hs : letI := hw23ActualFreeCircleOrbitChartedSpace act free
      ContMDiffOn IB IM ∞ s U)
    (ht : letI := hw23ActualFreeCircleOrbitChartedSpace act free
      ContMDiffOn IB IM ∞ t V)
    (hsec : ∀ q ∈ U, π (s q) = q) (htsec : ∀ q ∈ V, π (t q) = q) :
    letI := hw23ActualFreeCircleOrbitChartedSpace act free
    ∀ q ∈ U ∩ V, hw23ActualExteriorPullback (E:=B) (F:=E) s a.val.val q =
      hw23ActualExteriorPullback (E:=B) (F:=E) t a.val.val q := by
  intro q hq
  exact (hw23OriginalBasicFibre_localSection act free a hor hU hs hsec hq.1).symm.trans
    (hw23OriginalBasicFibre_localSection act free a hor hV ht htsec hq.2)

theorem hw23OriginalBasicFibre_descend_germ
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (a : Pure n) (hor : hw23OriginalHorizontal a) (q : Q) :
    letI := hw23ActualFreeCircleOrbitChartedSpace act free
    letI := hw23ActualFreeCircleOrbitIsManifold act free
    hw23OriginalBasicFibre_descend act free a hor ∈ germAlgebra IB Q q := by
  letI := hw23ActualFreeCircleOrbitChartedSpace act free
  letI := hw23ActualFreeCircleOrbitIsManifold act free
  obtain ⟨⟨p,W⟩,hq⟩ := hw23ActualCircleCover act free q
  have hq' : q ∈ W.orbitOpen := by
    change q ∈ range W.orbitAnchor
    rwa [W.quotientChart_source] at hq
  have hW : W.quotientChart ∈ atlas B Q := by
    change W.quotientChart ∈ range (fun U : Σ p : M, ActualStockFreeCircleWindow (E:=E) p => U.2.quotientChart)
    exact ⟨⟨p,W⟩,rfl⟩
  let U := W.orbitOpen
  let l : U → M := fun q => (W.principalProduct hW (1,q)).val
  classical
  let s (x : Q) : M := if h : x ∈ U then l ⟨x,h⟩ else p
  have hsl (x : U) : s x.val = l x := dif_pos x.property
  have hl : ContMDiff IB IM ∞ (fun x : U => s x.val) := by
    rw [funext hsl]
    exact W.principalProduct_smoothSection hW
  have hs : ContMDiffOn IB IM ∞ s (U:Set Q) := by
    intro x hx
    let y : U := ⟨x,hx⟩
    exact ((contMDiffAt_subtype_iff (x:=y)).mp (hl y)).contMDiffWithinAt
  have hsec (x : Q) (hx : x ∈ U) : π (s x) = x :=
    (congrArg π (hsl ⟨x,hx⟩)).trans (W.principalProduct_base hW 1 ⟨x,hx⟩)
  have hg := hw23ActualExteriorPullback_germ U.isOpen hs hq' (a.val.property.1 (s q))
  refine germAlgebra_eventuallyEq Q q hg ?_
  exact Filter.mem_of_superset (U.isOpen.mem_nhds hq') (fun _ hx =>
    hw23OriginalBasicFibre_localSection act free a hor U.isOpen hs hsec hx)

theorem hw23OriginalPositiveBasicDescends
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (a : Pure n) (hor : hw23OriginalHorizontal a) :
    letI := hw23ActualFreeCircleOrbitChartedSpace act free
    letI := hw23ActualFreeCircleOrbitIsManifold act free
    ∃! b : Sections IB Q,
      (∀ q, b ∈ germAlgebra IB Q q) ∧ (∀ q, b q ∈ ⋀[ℝ]^n (Module.Dual ℝ B)) ∧
      hw23ActualExteriorPullback (E:=E) (F:=B) π b = a.val.val := by
  letI := hw23ActualFreeCircleOrbitChartedSpace act free
  letI := hw23ActualFreeCircleOrbitIsManifold act free
  refine ⟨hw23OriginalBasicFibre_descend act free a hor,
    ⟨hw23OriginalBasicFibre_descend_germ act free a hor,
      hw23OriginalBasicFibre_descend_degree act free a hor,
      funext (hw23OriginalBasicFibre_descend_pull act free a hor)⟩,?_⟩
  intro b hb
  exact hw23OriginalBasicFibre_descend_unique act free a hor b hb.2.1 (congrFun hb.2.2)

#print axioms hw23OriginalBasicFibre_localSection
#print axioms hw23OriginalBasicFibre_sectionOverlap
#print axioms hw23OriginalBasicFibre_descend_germ
#print axioms hw23OriginalPositiveBasicDescends

end CannasHarness.HW23
