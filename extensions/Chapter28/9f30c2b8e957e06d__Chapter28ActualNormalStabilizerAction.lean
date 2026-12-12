import CannasHarness.Chapter28ActualStabilizerTransverseSlice

/-! The ACTUAL derivative action of H restricted to the ACTUAL transverse
normal subspace, with unchanged native H topology. Only continuity is
claimed in H; no subgroup smooth atlas is introduced. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualNormalStabilizerAction
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualStabilizerHaarCoordinate
open CannasHarness.Chapter28ActualStabilizerTransverseSlice
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable (ψ : SmoothAction D G E M) (p : M) {L N : Submodule ℝ E}
  (C : ActualStabilizerTransverseChart ψ p L N)

@[implicit_reducible]
def normalAction : MulAction ↥(ψ.stabilizer p) N where
  smul h v := ⟨stabilizerRepresentation ψ p h v.val,C.tangent_invariant h v.val v.property⟩
  one_smul v := by
    apply Subtype.ext
    change stabilizerRepresentation ψ p 1 v.val = v.val
    rw [map_one]
    rfl
  mul_smul h k v := by
    apply Subtype.ext
    change stabilizerRepresentation ψ p (h*k) v.val =
      stabilizerRepresentation ψ p h (stabilizerRepresentation ψ p k v.val)
    rw [map_mul]
    rfl

omit [CompleteSpace E] [IsTopologicalGroup G] in
theorem normalAction_continuous :
    letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
    Continuous (fun z : ↥(ψ.stabilizer p) × N ↦ z.1 • z.2) := by
  letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
  have hh : Continuous (fun z : ↥(ψ.stabilizer p) × N ↦ stabilizerRepresentation ψ p z.1 z.2.val) :=
    ((stabilizerRepresentation_continuous ψ p).comp continuous_fst).clm_apply
      (continuous_subtype_val.comp continuous_snd)
  exact hh.subtype_mk _

omit [CompleteSpace E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G]
  [CompactSpace G] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem normalAction_zero (h : ↥(ψ.stabilizer p)) :
    letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
    h • (0 : N) = 0 := by
  apply Subtype.ext
  change stabilizerRepresentation ψ p h (0 : E) = 0
  exact map_zero _

omit [CompleteSpace E] [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G]
  [CompactSpace G] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] in
theorem normalAction_inverseChart_equivariant (h : ↥(ψ.stabilizer p)) (v : N)
    (hv : v.val ∈ C.chart.target) :
    letI : MulAction ↥(ψ.stabilizer p) N := normalAction ψ p C
    C.chart.symm ((h • v : N).val) = ψ.action h.val (C.chart.symm v.val) := by
  obtain ⟨w,hw,_,he⟩ := C.slice_equivariant h v hv
  change C.chart.symm (stabilizerRepresentation ψ p h v.val) = _
  rwa [hw] at he

end CannasHarness.Chapter28ActualNormalStabilizerAction
