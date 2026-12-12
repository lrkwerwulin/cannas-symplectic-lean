import CannasHarness.Chapter07ActualCompactConvexCover
import CannasHarness.Chapter07ActualParametricConvexCoverCech

/-! Compact ambient entry point: construct a finite subordinate closed
convex cover and all corrected native local data from the actual closed
family and pointwise exactness. No finite chart cover is supplied. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology ContinuousAlternatingMap
open scoped ContDiff

namespace CannasHarness.Chapter07ActualCompactAmbientPrimitiveCocycle
open Chapter07ActualCompactConvexCover Chapter07ActualParametricConvexCoverCech
open Chapter07ActualParametricScalarPrimitive Chapter07ActualFiniteCechPrimitiveChoice
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "A₁" => (E [⋀^Fin 1]→L[ℝ] ℝ)
local notation "A₂" => (E [⋀^Fin 2]→L[ℝ] ℝ)

/-- The original analytic assumptions force a constructed compatible
jointly smooth local primitive descent presentation near the compact
set. This result does not yet assert a global primitive or a retraction
of an arbitrary compact manifold. -/
theorem exists_actual_compact_ambient_primitive_cocycle
    (s : Set ℝ) (hs : IsClosed s) (hCs : Convex ℝ s) (hIs : (interior s).Nonempty)
    (K W : Set E) (hK : IsCompact K) (hW : IsOpen W) (hKW : K⊆W)
    (B : ℝ×E→A₂) (hB : ContDiffOn ℝ ∞ B (s×ˢW))
    (hClosed : ∀t∈s,∀x∈W,extDeriv (fun y=>B (t,y)) x=0)
    (hExact : ∀t∈s,∃L : E→A₁,DifferentiableOn ℝ L W ∧
      ∀x∈W,extDeriv L x=B (t,x)) :
    ∃ C : NestedConvexCover K W,
      let U := fun i=>interior (C.outer i)
      ∃ (A : C.index→ℝ×E→A₁) (G : Edge U→ℝ×E→ℝ),
        (∀i,ContDiffOn ℝ ∞ (A i) (s×ˢC.outer i)) ∧
        (∀i t,t∈s→∀x∈U i,extDeriv (fun y=>A i (t,y)) x=B (t,x)) ∧
        (∀e : Edge U,ContDiffOn ℝ ∞ (G e) (s×ˢ(U e.1.1∩U e.1.2))) ∧
        (∀e : Edge U,∀t∈s,∀x∈U e.1.1∩U e.1.2,
          HasFDerivAt (fun y=>G e (t,y)) (asCovector (A e.1.2 (t,x))-asCovector (A e.1.1 (t,x))) x) ∧
        ∀t∈s,∀q : Triangle U,∀x∈U q.1.1∩U q.1.2.1∩U q.1.2.2,
          G (face12 U q) (t,x)-G (face02 U q) (t,x)+G (face01 U q) (t,x)=0 := by
  obtain ⟨C⟩:=exists_actual_compact_nested_convex_cover K W hK hW hKW
  letI := C.finiteIndex
  exact ⟨C,exists_convex_cover_smooth_primitive_cocycle s hs hCs hIs W hW C.outer
    (fun i=>(C.outer_neighborhood_properties i).1) (fun i=>(C.outer_neighborhood_properties i).2.1)
    (fun i=>(C.outer_neighborhood_properties i).2.2.1) (fun i=>(C.outer_neighborhood_properties i).2.2.2)
    B hB hClosed hExact⟩

#print axioms exists_actual_compact_ambient_primitive_cocycle
end CannasHarness.Chapter07ActualCompactAmbientPrimitiveCocycle

