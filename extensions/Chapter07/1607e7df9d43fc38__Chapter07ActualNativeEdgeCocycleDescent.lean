import CannasHarness.Chapter07ActualNativeOneFormDescent
import CannasHarness.Chapter07ActualFiniteCechPrimitiveChoice

/-! Descent directly from the verified actual finite-nerve output.
Nonempty overlaps use exactly their Edge witness; empty intersections
supply no extra assumptions. The input triple relation has exactly
the earlier d1 sign convention. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch07ActualNativeEdgeCocycleDescent
open Ch07ActualManifoldOverlapCoboundary Ch07ActualManifoldScalarDifferential
open Ch07ActualNativeOneFormDescent
open CannasHarness.Chapter07ActualFiniteCechPrimitiveChoice

variable {M ι : Type*}

/-- Extend actual Edge-cochains to all index pairs. Values assigned to
empty intersections never enter a genuine overlap equation. -/
def totalizeOverlap (U : ι→Set M) (G : Edge U→ℝ×M→ℝ)
    (i j : ι) : ℝ×M→ℝ := by
  classical
  exact if h : (U i∩U j).Nonempty then G ⟨(i,j),h⟩ else 0

theorem totalizeOverlap_edge (U : ι→Set M) (G : Edge U→ℝ×M→ℝ) (e : Edge U) :
    totalizeOverlap U G e.1.1 e.1.2=G e := by
  classical
  rcases e with ⟨⟨i,j⟩,he⟩
  simp [totalizeOverlap,he]

theorem totalizeOverlap_exact {U : ι→Set M} (G : Edge U→ℝ×M→ℝ) (s : Set ℝ)
    (hC : ∀t∈s,∀q : Triangle U,∀x∈U q.1.1∩U q.1.2.1∩U q.1.2.2,
      G (face12 U q) (t,x)-G (face02 U q) (t,x)+G (face01 U q) (t,x)=0) :
    ∀i j k t,t∈s→∀x∈U i∩U j∩U k,
      totalizeOverlap U G i j (t,x)+totalizeOverlap U G j k (t,x)=totalizeOverlap U G i k (t,x) := by
  intro i j k t ht x hx
  let q : Triangle U := ⟨(i,j,k),⟨x,hx⟩⟩
  have h01 : totalizeOverlap U G i j=G (face01 U q) := totalizeOverlap_edge U G (face01 U q)
  have h02 : totalizeOverlap U G i k=G (face02 U q) := totalizeOverlap_edge U G (face02 U q)
  have h12 : totalizeOverlap U G j k=G (face12 U q) := totalizeOverlap_edge U G (face12 U q)
  rw [h01,h02,h12]
  have h := hC t ht q x hx
  linarith only [h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

theorem totalizeOverlap_smooth {U : ι→Set M} (G : Edge U→ℝ×M→ℝ) (s : Set ℝ)
    (hG : ∀e : Edge U,ScalarSmoothOn (E := E) (G e) s (U e.1.1∩U e.1.2))
    (i j : ι) :
    ScalarSmoothOn (E := E) (totalizeOverlap U G i j) s (U i∩U j) := by
  classical
  by_cases h : (U i∩U j).Nonempty
  · rw [show totalizeOverlap U G i j=G ⟨(i,j),h⟩ from totalizeOverlap_edge U G ⟨(i,j),h⟩]
    exact hG ⟨(i,j),h⟩
  · intro p
    simp only [totalizeOverlap,h]
    exact contDiffOn_const

variable [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E] [T2Space M]
  [SigmaCompactSpace M] [Fintype ι]

/-- Feed the literal corrected finite Čech cocycle into actual manifold
descent. The output is a native global jointly smooth one-form family
whose true original chart exterior derivative is the given 2-form. -/
theorem exists_actual_global_primitive_from_edge_cocycle
    (U : ι→Set M) (hU : ∀i,IsOpen (U i)) (hCover : (univ : Set M)⊆⋃i,U i)
    (s : Set ℝ) (hs : UniqueDiffOn ℝ s)
    (B : ℝ→Form E M 2) (A : ι→ℝ→Form E M 1) (G : Edge U→ℝ×M→ℝ)
    (hA : ∀i,FormFamilySmoothOn (A i) s (U i))
    (hG : ∀e : Edge U,ScalarSmoothOn (E := E) (G e) s (U e.1.1∩U e.1.2))
    (hDA : ∀t∈s,∀i p y,y∈chartPatch (E := E) (U i) p→
      (B t).inChart p y=extDerivWithin ((A i t).inChart p) (chartAt E p).target y)
    (hDG : ∀e : Edge U,∀t∈s,∀x∈U e.1.1∩U e.1.2,
      spatialDifferential (E := E) (G e) t x=A e.1.2 t x-A e.1.1 t x)
    (hC : ∀t∈s,∀q : Triangle U,∀x∈U q.1.1∩U q.1.2.1∩U q.1.2.2,
      G (face12 U q) (t,x)-G (face02 U q) (t,x)+G (face01 U q) (t,x)=0) :
    ∃L : ℝ→Form E M 1,Form.IsSmoothFamily L s ∧
      ∀t∈s,Form.IsExteriorDerivative (B t) (L t) := by
  refine exists_actual_global_manifold_primitive_of_overlap_cocycle U hU hCover
    s hs B A (totalizeOverlap U G) hA (totalizeOverlap_smooth G s hG) hDA ?_
      (totalizeOverlap_exact G s hC)
  intro i j t ht x hx
  let e : Edge U := ⟨(i,j),⟨x,hx⟩⟩
  have he : totalizeOverlap U G i j=G e := totalizeOverlap_edge U G e
  rw [he]
  exact hDG e t ht x hx

#print axioms totalizeOverlap_edge
#print axioms totalizeOverlap_exact
#print axioms exists_actual_global_primitive_from_edge_cocycle
end CannasHarness.Smooth.Ch07ActualNativeEdgeCocycleDescent

