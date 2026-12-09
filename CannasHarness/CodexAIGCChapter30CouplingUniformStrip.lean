import CannasHarness.CodexAIGCChapter30CouplingNearZero
import Mathlib.Topology.Algebra.Group.Matrix

/-! Cannas da Silva §30.2 Lemma 30.5, physical201 / printed193, b002.
The genuine open nondegenerate locus and compact uniform moment strip. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Module ContinuousAlternatingMap
open scoped Manifold ContDiff Topology
namespace CannasHarness.Smooth.Ch30CouplingNearZero
open Ch17HodgeCovector

section Openness
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IM" => 𝓘(ℝ,E)

def leftNondegenerate (A : AlternatingFiber E 2) : Prop :=
  ∀ u : E, (∀ v : E, A ![u,v] = 0) → u = 0

private def detBilin (A : AlternatingFiber E 2) : LinearMap.BilinForm ℝ E :=
  let l := ContinuousLinearMap.coeLM ℝ (M := E) (N₃ := ℝ)
  let C := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  l.comp (C.symm.toLinearEquiv.toLinearMap.comp A.curryLeft.toLinearMap)

omit [FiniteDimensional ℝ E] in
private theorem detBilin_eval (A : AlternatingFiber E 2) (u v : E) :
    detBilin A u v = A ![u,v] := by
  let C := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  have h := congrArg (fun f : AlternatingFiber E 1 => f ![v]) (C.apply_symm_apply (A.curryLeft u))
  change detBilin A u v = A.curryLeft u ![v] at h
  exact h

private theorem detBilin_nondegenerate (A : AlternatingFiber E 2) :
    (detBilin A).Nondegenerate ↔ leftNondegenerate A := by
  constructor
  · intro h u hu
    apply h.1 u
    intro v
    rw [detBilin_eval]
    exact hu v
  · intro h
    refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft ?_
    intro u hu
    apply h u
    intro v
    rw [← detBilin_eval]
    exact hu v

omit [FiniteDimensional ℝ E] in
private theorem chart_leftNondegenerate (A : Form E M 2) (p : M) (y : E)
    (hy : y ∈ (chartAt E p).target) :
    leftNondegenerate (Form.inChart A p y) ↔
    leftNondegenerate (show AlternatingFiber E 2 from A ((chartAt E p).symm y)) := by
  let e := (chartAt E p).symm
  let L := ((mdifferentiable_chart (I := IM) p).symm.mfderiv hy)
  have hEval (u v : E) : Form.inChart A p y ![u,v] = A (e y) ![L u,L v] := by
    unfold Form.inChart Form.pullback
    change A (e y) ((L : E → E) ∘ ![u,v]) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  constructor
  · intro h u hu
    obtain ⟨a, rfl⟩ := L.surjective u
    have h0 : a = 0 := h a (fun b => (hEval a b).trans (hu (L b)))
    rw [h0,_root_.map_zero]
  · intro h u hu
    apply L.injective
    rw [_root_.map_zero]
    apply h (L u)
    intro v
    obtain ⟨t,rfl⟩ := L.surjective v
    exact (hEval u t).symm.trans (hu t)

/-- Actual chart determinant criterion: the locus of pointwise nondegenerate
tensors of a native smooth two-form is open. -/
theorem form_leftNondegenerate_isOpen (A : Form E M 2) (hA : A.IsSmooth) :
    IsOpen {p : M | leftNondegenerate (show AlternatingFiber E 2 from A p)} := by
  classical
  let b := Module.finBasis ℝ E
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  let c := chartAt E p
  let T := c.target
  let K (y : E) : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
    fun i j => Form.inChart A p y ![b i,b j]
  have hK : ContinuousOn K T := by
    intro y hy
    have h := (hA p).continuousOn y hy
    exact continuousWithinAt_pi.mpr (fun i => continuousWithinAt_pi.mpr (fun j =>
      (apply ℝ E ℝ ![b i,b j]).continuous.continuousAt.comp_continuousWithinAt h))
  have hdet : ContinuousOn (fun y => (K y).det) T := continuous_id.matrix_det.comp_continuousOn hK
  have hC (y : E) : (K y).det ≠ 0 ↔ leftNondegenerate (Form.inChart A p y) := by
    have hs : LinearMap.BilinForm.toMatrix b (detBilin (Form.inChart A p y)) = K y := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply,detBilin_eval]
    rw [← hs,← LinearMap.BilinForm.nondegenerate_iff_det_ne_zero,detBilin_nondegenerate]
  have hps : p ∈ c.source := mem_chart_source E p
  have hpt : c p ∈ T := c.map_source hps
  have hCp : leftNondegenerate (show AlternatingFiber E 2 from A (c.symm (c p))) := by
    have hEq : (show AlternatingFiber E 2 from A (c.symm (c p))) =
        (show AlternatingFiber E 2 from A p) :=
      congrArg (fun x : M => (show AlternatingFiber E 2 from A x)) (c.left_inv hps)
    rw [hEq]
    exact hp
  have hd0 : (K (c p)).det ≠ 0 := (hC _).mpr ((chart_leftNondegenerate A p _ hpt).mpr hCp)
  have hnear : ∀ᶠ y in 𝓝 (c p), y ∈ T ∧ (K y).det ≠ 0 := by
    have ht : ∀ᶠ y in 𝓝 (c p), y ∈ T := c.open_target.mem_nhds hpt
    have hn : ∀ᶠ y in 𝓝 (c p), (K y).det ≠ 0 :=
      ((hdet.continuousAt (c.open_target.mem_nhds hpt)).tendsto)
        (isClosed_singleton.isOpen_compl.mem_nhds hd0)
    exact ht.and hn
  have hc : ContinuousAt c p := c.continuousOn.continuousAt (c.open_source.mem_nhds hps)
  filter_upwards [c.open_source.mem_nhds hps,hc.tendsto.eventually hnear] with q hq hq'
  have hx := (chart_leftNondegenerate A p (c q) hq'.1).mp ((hC _).mp hq'.2)
  have hEq : (show AlternatingFiber E 2 from A (c.symm (c q))) =
      (show AlternatingFiber E 2 from A q) :=
    congrArg (fun x : M => (show AlternatingFiber E 2 from A x)) (c.left_inv hq)
  rwa [hEq] at hx

end Openness
section Uniform
variable {E F Z B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℝ,E) ∞ Z] [CompactSpace Z]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]
local instance (priority := 10) stripCharts : ChartedSpace (E × ℝ) (Z × ℝ) :=
  prodChartedSpace E Z ℝ ℝ
local instance stripManifold : IsManifold 𝓘(ℝ,E × ℝ) ∞ (Z × ℝ) := by
  have h : IsManifold (𝓘(ℝ,E).prod 𝓘(ℝ,ℝ)) ∞ (Z × ℝ) := inferInstance
  rw [modelWithCornersSelf_prod]
  exact h


omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ Z] [IsManifold 𝓘(ℝ,F) ∞ B] [CompactSpace Z] in
/-- At any point the actual smooth principal chart supplies the tangent
linear equivalence with the reduced direction and the one-dimensional orbit. -/
theorem principalCircle_model_dimension
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
    (ψ : SmoothAction ℝ G E Z) (π : Z → B) (hπ : IsPrincipalBundle (F := F) ψ π)
    (z : Z) : finrank ℝ E = finrank ℝ F + 1 := by
  obtain ⟨U,_,hy,e,hsrc,_,he,he',_,_⟩ := hπ.locally_trivial (π z)
  have hz : z ∈ e.source := hsrc ▸ hy
  have hd : e.MDifferentiable 𝓘(ℝ,E) (ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,ℝ)) :=
    ⟨he.mdifferentiableOn (by simp),he'.mdifferentiableOn (by simp)⟩
  let L : E ≃L[ℝ] F × ℝ := hd.mfderiv hz
  exact L.toLinearEquiv.finrank_eq.trans (by rw [Module.finrank_prod,Module.finrank_self])

/-- Lemma 30.5 on the actual native moment cylinder. Compactness is used
only in the tube step; it is not inferred from principal triviality. -/
theorem couplingForm_uniformStrip
    {G : Type*} [CommGroup G] [TopologicalSpace G] [ChartedSpace ℝ G]
    (ψ : SmoothAction ℝ G E Z) (π : Z → B) (w : SymplecticForm F B) (α : Form E Z 1) :
    couplingFormSymplecticStatement ψ π w α := by
  intro hπ hα
  let σ := couplingForm π w α
  obtain ⟨hs,hc⟩ := couplingForm_smooth_closed_native π hπ.projection_smooth w α hα.1
  let O : Set (Z × ℝ) := {p | leftNondegenerate (show AlternatingFiber (E × ℝ) 2 from σ p)}
  have hO : IsOpen O := form_leftNondegenerate_isOpen σ hs
  have h0 : (univ : Set Z) ×ˢ ({0} : Set ℝ) ⊆ O := by
    rintro ⟨z,t⟩ ⟨_,ht⟩
    have ht' : t = 0 := ht
    subst t
    intro u hu
    exact couplingForm_nondegenerate_at_zero ψ π hπ w α hα
      (principalCircle_model_dimension ψ π hπ z) z u hu
  obtain ⟨U,V,hU,hV,hu,hv,hUV⟩ :=
    generalized_tube_lemma (isCompact_univ (X := Z))
      (isCompact_singleton (x := (0:ℝ))) hO h0
  have h0v : (0:ℝ) ∈ V := hv (mem_singleton 0)
  obtain ⟨ε,hε,hεV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds h0v)
  refine ⟨ε,hε,?_,?_⟩
  · intro p
    exact (hs p).mono inter_subset_left
  · intro p hp
    change |p.2| < ε at hp
    have hpV : p.2 ∈ V := hεV (by
      simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hp)
    exact ⟨hc p,hUV ⟨hu (mem_univ _),hpV⟩⟩

end Uniform

#print axioms form_leftNondegenerate_isOpen
#print axioms couplingForm_uniformStrip
#print axioms principalCircle_model_dimension
end CannasHarness.Smooth.Ch30CouplingNearZero
