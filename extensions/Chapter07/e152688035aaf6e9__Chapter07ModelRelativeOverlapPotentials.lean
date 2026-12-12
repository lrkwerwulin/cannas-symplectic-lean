import CannasHarness.Chapter07SpatialDifferentialModelBridge
import CannasHarness.Chapter28ActualRelativeAdditiveCocycleCorrection

/-! On a compact ambient carrier, apply the exact earlier bounded
partition-of-unity gluing in the joint time-space model. The output is
restricted to an actual open neighborhood inside the carrier and does
not assume smooth data off the closed original time set. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace CannasHarness.Chapter07ModelRelativeOverlapPotentials
open Chapter07SpatialDifferentialModelBridge
open CannasHarness.Smooth.Ch07ActualNativeEdgeCocycleDescent
open CannasHarness.Chapter07ActualFiniteCechPrimitiveChoice
open Chapter28ActualRelativeAdditiveCocycleCorrection
variable {E : Type} {ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

/-- Exact scalar coboundaries near the compact set, from the literal
corrected nonempty-edge data. The partition and potentials are constructed,
not supplied, and extend across the cover seams in the actual model. -/
theorem exists_smooth_potentials_on_closed_carrier
    (s : Set ℝ) (hs : IsClosed s) (K V : Set E) (hK : IsClosed K) (hVK : V⊆K)
    (U : ι→Set E) (hU : ∀i,IsOpen (U i)) (hKU : K⊆⋃i,U i)
    (G : Edge U→ℝ×E→ℝ)
    (hG : ∀e : Edge U,ContDiffOn ℝ ∞ (G e) (s×ˢ(U e.1.1∩U e.1.2)))
    (hC : ∀t∈s,∀q : Triangle U,∀x∈U q.1.1∩U q.1.2.1∩U q.1.2.2,
      G (face12 U q) (t,x)-G (face02 U q) (t,x)+G (face01 U q) (t,x)=0) :
    ∃h : ι→ℝ×E→ℝ,(∀i,ContDiffOn ℝ ∞ (h i) (s×ˢ(V∩U i))) ∧
      ∀i j t,t∈s→∀x∈(V∩U i)∩U j,
        h j (t,x)-h i (t,x)=totalizeOverlap U G i j (t,x) := by
  let D := s×ˢK
  let P : ι→Set (ℝ×E) := fun i=>Prod.snd ⁻¹' U i
  let F := totalizeOverlap U G
  have hD : IsClosed D := hs.prod hK
  have hP (i : ι) : IsOpen (P i) := (hU i).preimage continuous_snd
  have hDP : D⊆⋃i,P i := by
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hKU hz.2)
    exact mem_iUnion_of_mem i hi
  have hF (i j : ι) : ContDiffOn ℝ ∞ (F i j) ((D∩P i)∩P j) := by
    have hh := totalizeOverlap_smooth G s
      (fun e=>(scalarSmoothOn_model_iff _ _ _).mpr (hG e)) i j
    exact ((scalarSmoothOn_model_iff _ _ _).mp hh).mono fun _ hz=>⟨hz.1.1.1,hz.1.2,hz.2⟩
  have hFC (i j k : ι) (z : ℝ×E) (hz : z∈D) (hi : z∈P i) (hj : z∈P j) (hk : z∈P k) :
      F i j z+F j k z=F i k z :=
    totalizeOverlap_exact G s hC i j k z.1 hz.1 z.2 ⟨⟨hi,hj⟩,hk⟩
  obtain ⟨a,ha,haD⟩:=exists_actual_relative_additive_coboundary D hD P hP hDP F hF hFC
  refine ⟨a,fun i=>(ha i).mono (fun _ h=>⟨⟨h.1,hVK h.2.1⟩,h.2.2⟩),?_⟩
  intro i j t ht x hx
  exact haD i j (t,x) ⟨⟨⟨ht,hVK hx.1.1⟩,hx.1.2⟩,hx.2⟩

#print axioms exists_smooth_potentials_on_closed_carrier
end CannasHarness.Chapter07ModelRelativeOverlapPotentials

