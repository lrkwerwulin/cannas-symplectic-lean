import CannasHarness.Chapter06RiemannianGlobalTrueNearestDomain
import CannasHarness.Chapter06RiemannianVariableDiskBuffer
import CannasHarness.Chapter06RiemannianNativeNoncompactExp
import CannasHarness.Chapter06RiemannianNormalProjectionSubmersion

/-! Cannas §6.2 general case. The true original normal exponential has
a positive continuous radius tending to zero at infinity. Its target
is exactly the strict radius sublevel at the actual closest point. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2250000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 55000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold ENNReal
open CannasHarness.Ch06NormalQuotient
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem OriginalUniqueSmoothGeodesic.reverse {G : SmoothRiemannianMetric E M}
    {x y : M} (h : OriginalUniqueSmoothGeodesic G x y) :
    OriginalUniqueSmoothGeodesic G y x := by
  obtain ⟨γ,hS,hMin,hU⟩ := h
  exact ⟨γ ∘ affineTime (-1) 1,
    hS.comp (affineTime_smooth (-1) 1).contMDiff.contMDiffOn reverseNormalized_mapsTo_unit,
    original_normalized_reverse_uniqueness hMin hU⟩

variable {F X : Type*} [FiniteDimensional ℝ E] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ,F) ∞ X]
local notation "IF" => 𝓘(ℝ,F)
local notation "Q" => QuotientModel E F
variable {i : X → M} (h : NativeImmersion (F := F) (E := E) i) (G : SmoothRiemannianMetric E M)
local notation "NB" => ActualNormalTotal (F := F) (E := E) i
local notation "NF" => ActualNormalFiber (F := F) (E := E) i
local notation "IN" => (ModelWithCorners.prod (𝓘(ℝ,F)) (𝓘(ℝ,Q)))

def actualVariableRadiusNeighborhood (i : X → M) (ε : X → ℝ) : Set M :=
  {y : M | ∃ x : X, originalPiecewiseEDist G (i x) y = originalEDistanceTo G (range i) y ∧
    originalPiecewiseEDist G (i x) y < ENNReal.ofReal (ε x)}

theorem actual_noncompact_variable_radius_normal_tube [SecondCountableTopology X] [Nonempty X]
    (hi : IsClosedEmbedding i) :
    let V := actualNormalPrebundle h
    letI := V.totalSpaceTopology
    letI := V.toFiberBundle
    letI := V.toVectorBundle
    letI := actualNormalPrebundle_isContMDiff h
    letI := V.contMDiffVectorBundle (n := ∞) IF
    ∃ (ε : X → ℝ) (g : CompactNativeExponential G (i '' (univ : Set X)))
      (e : PartialDiffeomorph IN IE NB M ∞),
      Continuous ε ∧ (∀ x, 0 < ε x) ∧ Tendsto ε (cocompact X) (𝓝 0) ∧
      e.source = {z : NB | actualNormalMagnitude h G z < ENNReal.ofReal (ε z.proj)} ∧
      e.target = actualVariableRadiusNeighborhood G i ε ∧
      e.source ⊆ (normalMetricToTangent h G) ⁻¹' g.domain ∧
      EqOn e (g.toFun ∘ normalMetricToTangent h G) e.source ∧
      (∀ x : X, i x ∈ e.target ∧ (e.symm (i x)).proj = x) ∧
      (∀ y ∈ e.target, ∀ x : X,
        originalPiecewiseEDist G (i x) y = originalEDistanceTo G (range i) y ↔ x = (e.symm y).proj) ∧
      ContMDiffOn IE IF ∞ (fun y : M => (e.symm y).proj) e.target ∧
      (∀ y ∈ e.target, Surjective (mfderiv IE IF (fun w : M => (e.symm w).proj) y)) ∧
      (∀ y ∈ e.target, originalEDistanceTo G (range i) y = actualNormalMagnitude h G (e.symm y) ∧
        OriginalUniqueSmoothGeodesic G y (i (e.symm y).proj)) := by
  let V := actualNormalPrebundle h
  letI := V.totalSpaceTopology
  letI := V.toFiberBundle
  letI := V.toVectorBundle
  letI := actualNormalPrebundle_isContMDiff h
  letI := V.contMDiffVectorBundle (n := ∞) IF
  obtain ⟨g⟩ := exists_native_exponential_near_any_section_subset G (i '' (univ : Set X))
  obtain ⟨e₀,hDom,hE,hZero,hTrue⟩ := exists_noncompact_true_normal_open_diffeomorphism h G hi g
  let L := normalMetricToTangent h G
  let f := g.toFun ∘ L
  have hZ (x : X) : e₀ (literalNormalZero x) = i x := by
    have hL : L (literalNormalZero x) = tangentZero (i x) := normalMetricToTangent_zero h G x
    exact (hE (hZero x)).trans (by
      change g.toFun (L (literalNormalZero x)) = _
      rw [hL,g.zero_identity _ (mem_image_of_mem i (mem_univ x))])
  have hIT : range i ⊆ e₀.target := by
    rintro _ ⟨x,rfl⟩
    exact hZ x ▸ e₀.toPartialEquiv.map_source (hZero x)
  obtain ⟨ε,hε,hp,hDecay,hRadius,hBuffer⟩ :=
    exists_decaying_true_normal_disk_and_ambient_buffer h G hi.isEmbedding e₀.open_target hIT
      e₀.open_source hZero
  let D : Set NB := {z | actualNormalMagnitude h G z < ENNReal.ofReal (ε z.proj)}
  have hRadius' : D ⊆ e₀.source := fun z hz => hRadius z hz
  have hD : IsOpen D := actual_variable_normal_disk_isOpen h G ε hε
  let e := restrictActualPartialDiffeomorph e₀ hD
  have hShape := restrictActualPartialDiffeomorph_shape e₀ hD
  have hSource : e.source = D := hShape.1.trans (inter_eq_right.mpr hRadius')
  have hEig : (e : NB → M) = e₀ := hShape.2.2.1
  have hSym : (e.symm : M → NB) = e₀.symm := hShape.2.2.2
  have hNear (y : M) (hy : y ∈ e₀.target) :
      (∀ x : X, originalPiecewiseEDist G (i x) y = originalEDistanceTo G (range i) y ↔
        x = (e₀.symm y).proj) ∧
      originalPiecewiseEDist G (i (e₀.symm y).proj) y = actualNormalMagnitude h G (e₀.symm y) ∧
      OriginalUniqueSmoothGeodesic G (i (e₀.symm y).proj) y := by
    let z := e₀.symm y
    have hz : z ∈ e₀.source := e₀.toPartialEquiv.map_target hy
    have hFz : f z = y := (hE hz).symm.trans (e₀.toPartialEquiv.right_inv hy)
    have hT := hTrue z hz
    change (∀ x : X, originalPiecewiseEDist G (i x) (f z) = originalEDistanceTo G (range i) (f z) ↔
        x = z.proj) ∧ originalPiecewiseEDist G (i z.proj) (f z) = actualNormalMagnitude h G z ∧
        OriginalUniqueSmoothGeodesic G (i z.proj) (f z) at hT
    rwa [hFz] at hT
  have hTarget : e.target = actualVariableRadiusNeighborhood G i ε := by
    ext y
    constructor
    · intro hy
      have hy₀ : y ∈ e₀.target := (hShape.2.1 ▸ hy).1
      have hzD : e₀.symm y ∈ D := (hShape.2.1 ▸ hy).2
      obtain ⟨hN,hL,_⟩ := hNear y hy₀
      refine ⟨(e₀.symm y).proj,(hN _).2 rfl,?_⟩
      rw [hL]
      exact hzD
    · rintro ⟨x,hx,hR⟩
      have hy₀ : y ∈ e₀.target := hBuffer x y hR
      obtain ⟨hN,hL,_⟩ := hNear y hy₀
      have hF := (hN x).1 hx
      have hzD : e₀.symm y ∈ D := by
        change actualNormalMagnitude h G (e₀.symm y) < ENNReal.ofReal (ε (e₀.symm y).proj)
        rw [← hL,← hF]
        exact hR
      exact hShape.2.1.symm ▸ ⟨hy₀,hzD⟩
  have hIn₀ : e.target ⊆ e₀.target := fun y hy => (hShape.2.1 ▸ hy).1
  have hEq : EqOn e f e.source := fun z hz =>
    (congrFun hEig z).trans (hE (hRadius' (hSource ▸ hz)))
  have hOnto (x : X) : i x ∈ e.target ∧ (e.symm (i x)).proj = x := by
    let z : NB := literalNormalZero x
    have hL : L z = tangentZero (i x) := normalMetricToTangent_zero h G x
    have hzD : z ∈ D := by
      change ENNReal.ofReal (Real.sqrt (originalTangentSquare G (L z))) < ENNReal.ofReal (ε x)
      rw [hL]
      simpa [originalTangentSquare,tangentZero] using ENNReal.ofReal_pos.2 (hp x)
    have hz : z ∈ e.source := hSource.symm ▸ hzD
    have hEz : e z = i x := (congrFun hEig z).trans (hZ x)
    have hInv : e.symm (i x) = z := hEz ▸ e.toPartialEquiv.left_inv hz
    exact ⟨hEz ▸ e.toPartialEquiv.map_source hz,congrArg Bundle.TotalSpace.proj hInv⟩
  have hProj : ContMDiff IN IF ∞ (Bundle.TotalSpace.proj : NB → X) :=
    Bundle.contMDiff_proj (IB := IF) (n := ∞) (E := NF)
  have hOn : ContMDiffOn IN IF ∞ (Bundle.TotalSpace.proj : NB → X) (univ : Set NB) := hProj.contMDiffOn
  have hMaps : MapsTo (e.symm : M → NB) e.target (univ : Set NB) := fun _ _ => mem_univ _
  refine ⟨ε,g,e,hε,hp,hDecay,hSource,hTarget,fun _ hz => hDom (hRadius' (hSource ▸ hz)),
    hEq,hOnto,?_,hOn.comp e.symm.contMDiffOn hMaps,?_,?_⟩
  · intro y hy x
    have hn := (hNear y (hIn₀ hy)).1 x
    rw [show e.symm y = e₀.symm y from congrFun hSym y]
    exact hn
  · intro y hy
    exact nearest_projection_surjective_derivative h e hy
  · intro y hy
    obtain ⟨hne,hLen,hGeod⟩ := hNear y (hIn₀ hy)
    rw [show e.symm y = e₀.symm y from congrFun hSym y]
    exact ⟨((hne _).2 rfl).symm.trans hLen,hGeod.reverse⟩

#print axioms OriginalUniqueSmoothGeodesic.reverse
#print axioms actual_noncompact_variable_radius_normal_tube
end CannasHarness.Smooth.Ch06RiemannianCoordinates
