import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Compactness.LocallyCompact
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch07ActualCompactCutoff
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- A genuinely constructed smooth compact cutoff equals one on an
ACTUAL open neighborhood of the compact set, and its entire CLOSED
support lies in the original open domain. No cutoff/support/radius
witness is supplied. -/
theorem exists_native_compact_cutoff (K O : Set M) (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K⊆O) :
    ∃ (ρ : M→ℝ) (L P : Set M),ContMDiff IE IR ∞ ρ ∧
      IsCompact L ∧ tsupport ρ⊆L ∧ L⊆O ∧
      IsOpen P ∧ K⊆P ∧ P⊆O ∧ (∀ x∈P,ρ x=1) ∧
      ∀ x : M,ρ x∈Icc (0 : ℝ) 1 := by
  letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional IE
  obtain ⟨L,hL,hKL,hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨f,hf1,hf0,hfr⟩ := exists_contMDiffMap_one_nhds_of_subset_interior IE hK.isClosed hKL (n := ⊤)
  have hsupp : Function.support f⊆L := by
    intro x hx
    by_contra hxL
    exact hx (hf0 x hxL)
  have hts : tsupport f⊆L := closure_minimal hsupp hL.isClosed
  obtain ⟨P,hP,hKP,hP1⟩ := mem_nhdsSet_iff_exists.mp hf1
  refine ⟨f,L,P∩O,f.contMDiff,hL,hts,hLO,hP.inter hO,?_,inter_subset_right,?_,hfr⟩
  · exact fun x hx=>⟨hKP hx,hKO hx⟩
  · exact fun x hx=>hP1 hx.1

#print axioms exists_native_compact_cutoff
end CannasHarness.Smooth.Ch07ActualCompactCutoff
