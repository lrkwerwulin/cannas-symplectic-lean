import CannasHarness.Chapter27ActualCompactFixedInteriorClopen
import CannasHarness.CodexAIGCVolume
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Compactness.Lindelof

/-! The genuine common fixed locus of a nontrivial compact action on a
connected original symplectic manifold is null for the original
Liouville measure. The native Bochner fixed slice is not an assumption. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000

noncomputable section
open Set Function Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle
open Ch27MorseFixed Ch27HigherRank
open CannasHarness.Chapter28CompactFixedTangentAverage

variable {D G M : Type} {n : ℕ}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M]
local notation "E" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,E)

/-- A real fixed chart gives a genuine open null patch in the ORIGINAL
measure whenever the original simultaneous fixed set has empty interior. -/
theorem actual_compact_fixed_liouville_null_locally
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (η : LiouvilleMeasure (n:=n) w)
    (hEmpty : interior (originalFixedSet ψ)=∅) (p : M) (hp : p∈originalFixedSet ψ) :
    ∃ U : Set M, IsOpen U ∧ p∈U ∧ η.measure (U∩originalFixedSet ψ)=0 := by
  obtain ⟨e,hpE,_he0,_he,heInv,_hInv,hFixed,_H⟩ :=
    exists_actual_fixed_locus_coordinates ψ p hp
  let F : Submodule ℝ E := fixedVectorSubspace (fixedTangentRepresentation ψ p hp)
  have hF : F≠⊤ := by
    intro hTop
    have hS : e.source⊆originalFixedSet ψ := by
      intro q hq
      apply (hFixed q hq).mpr
      change e q∈F
      rw [hTop]
      exact Submodule.mem_top
    have hpi : p∈interior (originalFixedSet ψ) := interior_maximal hS e.open_source hpE
    rw [hEmpty] at hpi
    exact hpi
  let c := chartAt E p
  let U := c.source∩e.source
  let T := e.target∩e.symm ⁻¹' c.source
  let Q := T∩(F : Set E)
  let f : E→E := c ∘ e.symm
  have hU : IsOpen U := c.open_source.inter e.open_source
  have hT : IsOpen T := e.isOpen_inter_preimage_symm c.open_source
  have hQm : MeasurableSet Q :=
    hT.measurableSet.inter (Submodule.closed_of_finiteDimensional F).measurableSet
  have hQ0 : (volume : Measure E) Q=0 :=
    measure_mono_null inter_subset_right (Measure.addHaar_submodule volume F hF)
  have hc : ContMDiffOn IE IE ∞ c c.source := contMDiffOn_chart
  have hf : ContDiffOn ℝ ∞ f T :=
    (hc.comp (heInv.mono inter_subset_left) (fun _ hx => hx.2)).contDiffOn
  have hDf (z : E) (hz : z∈Q) : HasFDerivWithinAt f (fderiv ℝ f z) Q z :=
    ((hf.contDiffAt (hT.mem_nhds hz.1)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hfi : InjOn f Q := by
    intro a ha b hb hab
    exact e.symm.injOn ha.1.1 hb.1.1 (c.injOn ha.1.2 hb.1.2 hab)
  let Z := f '' Q
  have hZm : MeasurableSet Z := measurable_image_of_fderivWithin hQm hDf hfi
  have hZ0 : (volume:Measure E) Z=0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun z hz => (hDf z hz).differentiableWithinAt) hQ0
  have hZc : Z⊆c.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact c.map_source hz.1.2
  have hPhysical : η.measure (c.symm '' Z)=0 := by
    rw [η.local_density p Z hZm hZc,Measure.restrict_eq_zero.mpr hZ0,lintegral_zero_measure]
  refine ⟨U,hU,⟨mem_chart_source E p,hpE⟩,measure_mono_null ?_ hPhysical⟩
  intro q hq
  have heq : e.symm (e q)=q := e.left_inv hq.1.2
  have hqT : e q∈T := by
    refine ⟨e.map_source hq.1.2,?_⟩
    change e.symm (e q)∈c.source
    rw [heq]
    exact hq.1.1
  have hqQ : e q∈Q := ⟨hqT,(hFixed q hq.1.2).mp hq.2⟩
  have hfq : f (e q)=c q := congrArg c heq
  refine ⟨c q,⟨e q,hqQ,hfq⟩,c.left_inv hq.1.1⟩

/-- The entire original common fixed locus is genuine Liouville-null.
A single moved point suffices; no faithfulness, Hamiltonian action,
finiteness of components or Sard theorem is used. -/
theorem actual_compact_nontrivial_fixed_liouville_null [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M]
    (ψ : SmoothAction D G E M) (w : SymplecticForm E M) (η : LiouvilleMeasure (n:=n) w)
    (hMove : ∃ (p : M) (g : G), ψ.action g p≠p) : η.measure (originalFixedSet ψ)=0 := by
  let F := originalFixedSet ψ
  have hF := (actual_proper_compact_fixed_closed_empty_interior ψ hMove).2
  by_cases hn : F.Nonempty
  · letI : Nonempty F := nonempty_subtype.mpr hn
    have hLoc (p : F) := actual_compact_fixed_liouville_null_locally ψ w η hF p.1 p.2
    choose U hU hmem hnull using hLoc
    have hCover : F ⊆ ⋃ p : F,U p :=
      fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,hmem ⟨p,hp⟩⟩
    obtain ⟨g,hg⟩ := (HereditarilyLindelofSpace.isLindelof F).indexed_countable_subcover U hU hCover
    apply measure_mono_null _ (measure_iUnion_null (fun i => hnull (g i)))
    intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hg hp)
    exact mem_iUnion.mpr ⟨i,hi,hp⟩
  · have hE : F=∅ := not_nonempty_iff_eq_empty.mp hn
    change η.measure F=0
    rw [hE,measure_empty]

#print axioms actual_compact_fixed_liouville_null_locally
#print axioms actual_compact_nontrivial_fixed_liouville_null
end CannasHarness.Smooth.Ch30BookCircle
