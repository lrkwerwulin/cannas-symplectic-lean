import CannasHarness.Chapter09NativeNormalScaling
import Mathlib.Topology.Compactness.Compact
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09NormalRadialCore
open Ch09GeneralNormalAtlas Ch09NativeNormalScaling
variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The actual maximal radial core for [0,1], not an arbitrary
open tube asserted to be fibrewise convex. -/
def radialCore (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (O : Set (OrthogonalNormalBundle S g)) : Set (OrthogonalNormalBundle S g) :=
  {n | ∀ t∈Icc (0 : ℝ) 1,scale S g t n∈O}

omit [T2Space M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem radialCore_subset (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (O : Set (OrthogonalNormalBundle S g)) : radialCore S g O⊆O := by
  intro n hn
  have h := hn 1 ⟨zero_le_one,le_rfl⟩
  rwa [scale_one] at h

omit [T2Space M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem zero_mem_radialCore (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (O : Set (OrthogonalNormalBundle S g)) (hz : ∀ p : N,orthogonalNormalPoint p 0∈O)
    (p : N) : orthogonalNormalPoint (S := S) (g := g) p 0∈radialCore S g O := by
  intro t _
  rw [scale_normalPoint,smul_zero]
  exact hz p

omit [T2Space M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Actual invariance under the whole closed strip, with the
original base and genuine scalar multiplication retained. -/
theorem scale_mem_radialCore (S : ClosedSubmanifold F N E M)
    (g : SmoothRiemannianMetric E M) (O : Set (OrthogonalNormalBundle S g))
    (n : OrthogonalNormalBundle S g) (hn : n∈radialCore S g O)
    (t : ℝ) (ht : t∈Icc (0 : ℝ) 1) :
    scale S g t n∈radialCore S g O := by
  intro s hs
  rw [scale_mul]
  apply hn (s*t)
  refine ⟨mul_nonneg hs.1 ht.1,?_⟩
  simpa only [one_mul] using mul_le_mul hs.2 ht.2 ht.1 zero_le_one

/-- Openness is derived by the genuine compact-time tube lemma;
it is not an infinite-intersection openness assertion. -/
theorem radialCore_open (S : ClosedSubmanifold F N E M) (g : SmoothRiemannianMetric E M)
    (O : Set (OrthogonalNormalBundle S g)) (hO : IsOpen O) :
    IsOpen (radialCore S g O) := by
  letI := nativeAtlas S g
  letI := native_manifold S g
  have hc : Continuous (fun z : OrthogonalNormalBundle S g×ℝ=>scale S g z.2 z.1) :=
    (scale_smooth S g).continuous.comp (continuous_snd.prodMk continuous_fst)
  apply isOpen_iff_mem_nhds.mpr
  intro n hn
  let P : Set (OrthogonalNormalBundle S g×ℝ) :=
    (fun z=>scale S g z.2 z.1)⁻¹' O
  have hP : IsOpen P := hO.preimage hc
  have hprod : ({n} : Set (OrthogonalNormalBundle S g))×ˢIcc (0 : ℝ) 1⊆P := by
    rintro ⟨m,t⟩ ⟨hm,ht⟩
    have hmn : m=n := mem_singleton_iff.mp hm
    subst m
    exact hn t ht
  obtain ⟨U,V,hU,_,hnU,hIV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hP hprod
  apply Filter.mem_of_superset (hU.mem_nhds (hnU (mem_singleton n)))
  intro m hm t ht
  exact hUV (show (m,t)∈U×ˢV from ⟨hm,hIV ht⟩)

#print axioms radialCore_subset
#print axioms zero_mem_radialCore
#print axioms scale_mem_radialCore
#print axioms radialCore_open
end CannasHarness.Smooth.Ch09NormalRadialCore
