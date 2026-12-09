import CannasHarness.CodexAIGCChapter24NativeRefinementEmbedding

/-! Genuine common refinement at one overlapped regular orbit: make a
third real disk centered at the original overlap representative and
restrict it into the two independently certified smooth overlaps. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch24FiniteStabilizer

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {ψ : SmoothAction D G E M} {μ : M → D →L[ℝ] ℝ} {p₀ p₁ p₂ : M}
  {P₀ : E →L[ℝ] (orbitLinear ψ p₀).range}
  {P₁ : E →L[ℝ] (orbitLinear ψ p₁).range} {P₂ : E →L[ℝ] (orbitLinear ψ p₂).range}
  {K₀ K₁ K₂ : Type*} [NormedAddCommGroup K₀] [NormedSpace ℝ K₀]
  [NormedAddCommGroup K₁] [NormedSpace ℝ K₁] [NormedAddCommGroup K₂] [NormedSpace ℝ K₂]

section Candidate

variable [ContinuousMul G]

/-- The centered source group is the actual stabilizer, not a supplied
isomorphic model. Keep the certified orbit transport while installing
the previously proved local smooth inverse. -/
theorem exists_nativeDiskRefinementCandidate
    (S₀ : NativeSmoothOverlapDisk ψ μ p₀ P₀ K₀)
    (S₁ : NativeSmoothOverlapDisk ψ μ p₁ P₁ K₁)
    {η : SymplecticForm E M} (hμ : IsMomentMap ψ η μ)
    [Finite ↥(ψ.stabilizer p₀)]
    (v : K₁) (hv : v ∈ S₁.disk)
    (g : G) (hg : ψ.action g p₀ = S₁.param v) :
    Nonempty (NativeDiskRefinementCandidate S₀ S₁ g v) := by
  have hg' : ψ.action g (S₀.param 0) = S₁.param v := by
    rwa [S₀.param_zero]
  obtain ⟨l,r,_,hr,hj,Q,_,hQEq⟩ :=
    exists_nativeOverlapEquivariantLiftPatch S₀ S₁ hμ 0 S₀.zero_in v hv g hg'
  have hh : ψ.action g⁻¹ (S₁.param v) = S₀.param 0 := by
    rw [← hg',← ψ.mul,inv_mul_cancel,ψ.one]
  obtain ⟨R⟩ := exists_nativeOverlapLiftPatch S₁ S₀ hμ v hv 0 S₀.zero_in g⁻¹ hh
  obtain ⟨T,hTQ,_⟩ := exists_nativeOverlapSmoothEquivalence_of_patches Q R hg'
  let J := ψ.stabilizer (S₀.param 0)
  have hLe : ψ.stabilizer p₀ ≤ J := by
    intro h hh
    change ψ.action h (S₀.param 0) = S₀.param 0
    rw [S₀.param_zero]
    exact hh
  let i := Subgroup.inclusion hLe
  let j := r.comp i
  have hi : Function.Injective i := fun _ _ h ↦ Subtype.ext
    (congrArg (fun z : J ↦ z.val) h)
  have hj' : Function.Injective j := hr.comp hi
  have hLeft (h : ψ.stabilizer p₀) : l (i h) = h :=
    Subtype.ext ((hj (i h)).1)
  refine ⟨⟨j,hj',fun h ↦ (hj (i h)).2,T,?_,?_⟩⟩
  · intro h u hu
    have he := hQEq (i h) u (hTQ hu)
    rw [hLeft h] at he
    rw [T.forward]
    exact he
  · intro u hu
    refine ⟨nativeOverlapMove S₀ S₁ g u,?_⟩
    rw [T.forward]
    exact (Q.lifted u (hTQ hu)).symm

end Candidate

variable [FiniteDimensional ℝ D] [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G] [T2Space M]

/-- At the genuine common orbit, construct a third actual centered
disk and two genuine equivariant smooth open embeddings. The first
uses the identity transporter, and the second uses the supplied
actual orbit transporter. The same positive-definite averaged disk
is the whole source of both embeddings. -/
theorem exists_nativeCommonDiskRefinement
    (S₁ : NativeSmoothOverlapDisk ψ μ p₁ P₁ K₁)
    (S₂ : NativeSmoothOverlapDisk ψ μ p₂ P₂ K₂)
    {η : SymplecticForm E M} (hμ : IsMomentMap ψ η μ)
    (u : K₁) (hu : u ∈ S₁.disk) (v : K₂) (hv : v ∈ S₂.disk)
    (g : G) (hg : ψ.action g (S₁.param u) = S₂.param v)
    (hreg : Function.Surjective (momentLinear (E := E) μ (S₁.param u))) :
    let z := S₁.param u
    ∃ P : E →L[ℝ] (orbitLinear ψ z).range,
      let K := momentCutKernel μ z P
      ∃ S : NativeSmoothOverlapDisk ψ μ z P K,
        (∀ h, S.linear h = momentCutTangent ψ η μ hμ z P S.keepsGauge h) ∧
        letI : Finite ↥(ψ.stabilizer z) := stabilizer_finite_of_moment_regular ψ η μ hμ z hreg
        letI : Fintype ↥(ψ.stabilizer z) := Fintype.ofFinite _
        ∃ δ : ℝ, 0 < δ ∧ S.disk = {w | finiteAveragedInner S.linear toEuclidean w w < δ} ∧
          ∃ (e₁ : NativeDiskRefinementEmbedding S S₁) (e₂ : NativeDiskRefinementEmbedding S S₂),
            e₁.transporter = 1 ∧ e₂.transporter = g ∧ e₁.map 0 = u ∧ e₂.map 0 = v := by
  dsimp only
  let z := S₁.param u
  letI : Finite ↥(ψ.stabilizer z) := stabilizer_finite_of_moment_regular ψ η μ hμ z hreg
  letI : Fintype ↥(ψ.stabilizer z) := Fintype.ofFinite _
  letI : ContinuousMul G := continuousMul_of_contMDiffMul 𝓘(ℝ,D) ∞
  obtain ⟨_,P,_,_,S,hLin,_⟩ := momentRegular_exists_nativeSmoothOverlapDisk ψ η μ hμ z hreg
  obtain ⟨A₁⟩ := exists_nativeDiskRefinementCandidate S S₁ hμ u hu 1 (ψ.one z)
  obtain ⟨A₂⟩ := exists_nativeDiskRefinementCandidate S S₂ hμ v hv g hg
  let K := momentCutKernel μ z P
  let U : Set K := A₁.overlap.map.source ∩ A₂.overlap.map.source
  have hU : IsOpen U := A₁.overlap.map.open_source.inter A₂.overlap.map.open_source
  have hU0 : (0 : K) ∈ U := ⟨A₁.overlap.source_center,A₂.overlap.source_center⟩
  obtain ⟨δ,hδ,hBo,hB0,hBU,hBI⟩ := exists_finiteAveragedDisk S.linear toEuclidean
    S.linear_one S.linear_mul U (hU.mem_nhds hU0)
  let B : Set K := {w | finiteAveragedInner S.linear toEuclidean w w < δ}
  have hBS₁ : B ⊆ A₁.overlap.map.source := hBU.trans inter_subset_left
  have hBS₂ : B ⊆ A₂.overlap.map.source := hBU.trans inter_subset_right
  let T := S.restrictInvariant B hBo hB0 (hBS₁.trans A₁.overlap.in_source) hBI
  let E₁ : NativeDiskRefinementEmbedding T S₁ := A₁.restrict B hBo hB0 hBS₁ hBI
  let E₂ : NativeDiskRefinementEmbedding T S₂ := A₂.restrict B hBo hB0 hBS₂ hBI
  exact ⟨P,T,hLin,δ,hδ,rfl,E₁,E₂,rfl,rfl,A₁.overlap.center,A₂.overlap.center⟩

end CannasHarness.Smooth.Ch24FiniteSlice
