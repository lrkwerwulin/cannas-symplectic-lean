import CannasHarness.Chapter06RiemannianCompactMetricDisk
import CannasHarness.Chapter06RiemannianNormalTotalChart
import CannasHarness.Chapter06RiemannianSmoothNormalEmbedding
import CannasHarness.Chapter06NormalQuotientProjectionTopology

/-! The literal quotient norm is the norm of the genuine orthogonal
representative. Its inclusion into the ambient tangent bundle is an
embedding, so the ambient uniform disk gives the genuine normal one. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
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
local notation "TM" => TangentBundle IE M
local notation "IT" => (ModelWithCorners.prod (𝓘(ℝ,E)) (𝓘(ℝ,E)))
variable {i : X → M} (h : NativeImmersion (F := F) (E := E) i) (G : SmoothRiemannianMetric E M)
local notation "NB" => ActualNormalTotal (F := F) (E := E) i
local notation "NF" => ActualNormalFiber (F := F) (E := E) i
local notation "AB" => AmbientAlong (E := E) i
local notation "IN" => (ModelWithCorners.prod (𝓘(ℝ,F)) (𝓘(ℝ,Q)))

theorem normalMetricToTangent_isEmbedding (hi : IsEmbedding i) :
    let V := actualNormalPrebundle h
    letI := V.totalSpaceTopology
    IsEmbedding (normalMetricToTangent h G) := by
  let V := actualNormalPrebundle h
  letI := V.totalSpaceTopology
  letI := V.toFiberBundle
  letI := V.toVectorBundle
  letI := actualNormalPrebundle_isContMDiff h
  letI := V.contMDiffVectorBundle (n := ∞) IF
  let L : NB → TM := normalMetricToTangent h G
  let j : NB → AB := fun z => ⟨z.proj,nativeMetricNormalLift h G z.proj z.snd⟩
  let k : AB → TM := Pullback.lift i
  let P : AB → X × TM := pullbackTotalSpaceEmbedding i
  have hP₀ : IsInducing P :=
    inducing_pullbackTotalSpaceEmbedding E (TangentSpace IE) i
  have hPi : Injective P := by
    rintro ⟨x,u⟩ ⟨y,v⟩ he
    have hxy : x = y := congrArg Prod.fst he
    subst y
    have hv : (⟨i x,u⟩ : TM) = ⟨i x,v⟩ := congrArg Prod.snd he
    have huv : u = v :=
      (Bundle.TotalSpace.mk_injective (F := E) (E := TangentSpace IE) (b := i x)) hv
    subst v
    rfl
  have hP : IsEmbedding P := ⟨hP₀,hPi⟩
  have hL : Continuous L := (normalMetricToTangent_smooth h G).continuous
  have hj : Continuous j := by
    apply hP₀.continuous_iff.2
    exact (FiberBundle.continuous_proj (F := Q) (E := NF)).prodMk hL
  have hjE : IsEmbedding j := by
    have hQ := actual_normal_quotient_projection_continuous h
    have hh : LeftInverse (normalQuotientProjection (F := F) (E := E) i) j := by
      rintro ⟨x,v⟩
      exact congrArg (Bundle.TotalSpace.mk x) (nativeMetricNormalLift_correct h G x v).2
    exact hh.isEmbedding hQ hj
  have hk : IsEmbedding k := by
    let m : TM → M × TM := fun z => (z.proj,z)
    have hm : Continuous m :=
      (FiberBundle.continuous_proj (F := E) (E := TangentSpace IE)).prodMk continuous_id
    have hkC : Continuous k := Pullback.continuous_lift E (TangentSpace IE) i
    have hM : IsEmbedding (m ∘ k) :=
      (hi.prodMap (Topology.IsEmbedding.id : IsEmbedding (id : TM → TM))).comp hP
    exact IsEmbedding.of_comp hkC hm hM
  exact hk.comp hjE

/-- All genuine normal vectors of one radius over a compact base lie
in every prescribed open neighborhood of the actual zero section. -/
theorem normal_metricDisk_near_compact (hi : IsEmbedding i)
    {K : Set X} (hK : IsCompact K) {U : Set NB}
    (hU : letI := (actualNormalPrebundle h).totalSpaceTopology; IsOpen U)
    (hKU : MapsTo (literalNormalZero (F := F) (E := E) (i := i)) K U) :
    ∃ r > 0, ∀ z : NB, z.proj ∈ K →
      originalTangentSquare G (normalMetricToTangent h G z) < r → z ∈ U := by
  letI := (actualNormalPrebundle h).totalSpaceTopology
  let L := normalMetricToTangent h G
  have hEmb := normalMetricToTangent_isEmbedding h G hi
  have hO : IsOpen U := hU
  obtain ⟨D,hDo,hD⟩ := hEmb.isInducing.isOpen_iff.1 hO
  have h0 : MapsTo (tangentZero (E := E)) (i '' K) D := by
    rintro _ ⟨x,hx,rfl⟩
    have hxU : literalNormalZero (F := F) (E := E) (i := i) x ∈ U := hKU hx
    rw [← hD] at hxU
    change L (literalNormalZero (F := F) (E := E) (i := i) x) ∈ D at hxU
    rwa [show L (literalNormalZero (F := F) (E := E) (i := i) x) = tangentZero (i x)
      from normalMetricToTangent_zero h G x] at hxU
  obtain ⟨r,hr,hR⟩ := original_metricDisk_near_compact G (hK.image hi.continuous) hDo h0
  refine ⟨r,hr,?_⟩
  intro z hz hsv
  have hD' : L z ∈ D := hR (L z) (mem_image_of_mem i hz) hsv
  exact hD ▸ hD'

#print axioms normalMetricToTangent_isEmbedding
#print axioms normal_metricDisk_near_compact
end CannasHarness.Smooth.Ch06RiemannianCoordinates
