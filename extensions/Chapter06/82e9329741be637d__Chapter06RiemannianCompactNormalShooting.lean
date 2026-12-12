import CannasHarness.Chapter06RiemannianCompactLocalDiffeomorph
import CannasHarness.Chapter06RiemannianNormalLocalDiffeomorph
import CannasHarness.Chapter06RiemannianNormalMetricDisk

/-! The genuine compact normal shooting map is an actual smooth
diffeomorphism onto an open ambient set on one domain. The domain
contains a single positive normal metric disk above the compact
base, not just individual local inverse branches. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1350000
set_option maxSynthPendingDepth 5
set_option synthInstance.maxHeartbeats 50000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold
open CannasHarness.Ch06NormalQuotient
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E F X M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ,F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
local notation "Q" => QuotientModel E F
local notation "IT" => (ModelWithCorners.prod (𝓘(ℝ,E)) (𝓘(ℝ,E)))
variable {i : X → M} (h : NativeImmersion (F := F) (E := E) i) (G : SmoothRiemannianMetric E M)
local notation "NB" => ActualNormalTotal (F := F) (E := E) i
local notation "NF" => ActualNormalFiber (F := F) (E := E) i
local notation "IN" => (ModelWithCorners.prod (𝓘(ℝ,F)) (𝓘(ℝ,Q)))

theorem exists_actual_compact_normal_shooting_diffeomorphism [Nonempty X] (hi : IsEmbedding i)
    {K : Set X} (hK : IsCompact K) :
    let V := actualNormalPrebundle h
    letI := V.totalSpaceTopology
    letI := V.toFiberBundle
    letI := V.toVectorBundle
    letI := actualNormalPrebundle_isContMDiff h
    letI := V.contMDiffVectorBundle (n := ∞) IF
    ∃ (g : CompactNativeExponential G (i '' K)) (e : PartialDiffeomorph IN IE NB M ∞) (r : ℝ),
      0 < r ∧ MapsTo (literalNormalZero (F := F) (E := E)) K e.source ∧
      e.source ⊆ (normalMetricToTangent h G) ⁻¹' g.domain ∧
      EqOn e (g.toFun ∘ normalMetricToTangent h G) e.source ∧
      ∀ z : NB, z.proj ∈ K → originalTangentSquare G (normalMetricToTangent h G z) < r → z ∈ e.source := by
  let V := actualNormalPrebundle h
  letI := V.totalSpaceTopology
  letI := V.toFiberBundle
  letI := V.toVectorBundle
  letI := actualNormalPrebundle_isContMDiff h
  letI := V.contMDiffVectorBundle (n := ∞) IF
  letI : Nonempty NB := ⟨literalNormalZero (Classical.choice ‹Nonempty X›)⟩
  obtain ⟨g⟩ := exists_compact_native_exponential G (i '' K) (hK.image hi.continuous)
  let L := normalMetricToTangent h G
  let f := g.toFun ∘ L
  let u : X → NB := literalNormalZero
  let Z := u '' K
  let D := L ⁻¹' g.domain
  have hu : Continuous u := Bundle.Trivialization.continuous_zeroSection ℝ
  have hZ : IsCompact Z := hK.image hu
  have hL : ContMDiff IN IT ∞ L := normalMetricToTangent_smooth h G
  have hDo : IsOpen D := g.domain_open.preimage hL.continuous
  have hF : ContMDiffOn IN IE ∞ f D := g.smooth.comp hL.contMDiffOn (fun _ hz => hz)
  have hD (x : X) (hx : x ∈ K) : u x ∈ D := by
    change L (u x) ∈ g.domain
    rw [show L (u x) = tangentZero (i x) from normalMetricToTangent_zero h G x]
    exact g.includes_zero (mem_image_of_mem i hx)
  have hF0 (x : X) (hx : x ∈ K) : f (u x) = i x := by
    change g.toFun (L (u x)) = _
    rw [show L (u x) = tangentZero (i x) from normalMetricToTangent_zero h G x,
      g.zero_identity _ (mem_image_of_mem i hx)]
  have hZD : Z ⊆ D := by
    rintro _ ⟨x,hx,rfl⟩
    exact hD x hx
  have hInj : InjOn f Z := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hE
    rw [hF0 x hx,hF0 y hy] at hE
    exact congrArg u (hi.injective hE)
  have hLoc : ∀ z ∈ Z, IsLocalDiffeomorphAt IN IE ∞ f z := by
    rintro _ ⟨x,hx,rfl⟩
    exact actual_normal_shooting_local_diffeomorph_at_zero h G g hx
  obtain ⟨e,hZe,hED,hEq⟩ := compact_partialDiffeomorph_of_local hZ hDo hZD f hF hInj hLoc
  have hKsubset : MapsTo u K e.source := fun x hx => hZe (mem_image_of_mem u hx)
  obtain ⟨r,hr,hDisk⟩ := normal_metricDisk_near_compact h G hi hK e.open_source hKsubset
  exact ⟨g,e,r,hr,hKsubset,hED,hEq,hDisk⟩

#print axioms exists_actual_compact_normal_shooting_diffeomorphism
end CannasHarness.Smooth.Ch06RiemannianCoordinates
