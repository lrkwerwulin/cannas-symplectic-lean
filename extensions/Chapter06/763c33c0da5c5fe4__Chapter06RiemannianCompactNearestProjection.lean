import CannasHarness.Chapter06RiemannianCompactNormalShooting
import CannasHarness.Chapter06RiemannianAnyNearestLifted
import CannasHarness.Chapter06RiemannianCompactExpCompetitor
import CannasHarness.Chapter06RiemannianRestrictActualDiffeomorph

/-! Exact original Riemannian tubular neighborhood. One normal metric
disk maps by the actual normal exponential onto the actual strict
intrinsic-distance neighborhood. Its inverse gives the unique
nearest point, not a merely formal bundle projection. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option maxSynthPendingDepth 6
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Bundle Manifold
open scoped ContDiff Manifold ENNReal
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
variable {i : X → M} (h : NativeImmersion (F := F) (E := E) i) (G : SmoothRiemannianMetric E M)
local notation "NB" => ActualNormalTotal (F := F) (E := E) i
local notation "NF" => ActualNormalFiber (F := F) (E := E) i
local notation "IN" => (ModelWithCorners.prod (𝓘(ℝ,F)) (𝓘(ℝ,Q)))

def actualNormalMagnitude (z : NB) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (originalTangentSquare G (normalMetricToTangent h G z)))

theorem exists_actual_compact_nearest_tube [CompactSpace X] [Nonempty X] (hi : IsEmbedding i) :
    let V := actualNormalPrebundle h
    letI := V.totalSpaceTopology
    letI := V.toFiberBundle
    letI := V.toVectorBundle
    letI := actualNormalPrebundle_isContMDiff h
    letI := V.contMDiffVectorBundle (n := ∞) IF
    ∃ (d : ℝ≥0∞) (g : CompactNativeExponential G (range i)) (e : PartialDiffeomorph IN IE NB M ∞),
      0 < d ∧ d < (⊤ : ℝ≥0∞) ∧
      e.source = {z : NB | actualNormalMagnitude h G z < d} ∧
      e.target = {y : M | originalEDistanceTo G (range i) y < d} ∧
      e.source ⊆ (normalMetricToTangent h G) ⁻¹' g.domain ∧
      EqOn e (g.toFun ∘ normalMetricToTangent h G) e.source ∧
      (∀ x : X, literalNormalZero (F := F) (E := E) (i := i) x ∈ e.source ∧
        e (literalNormalZero (F := F) (E := E) (i := i) x) = i x) ∧
      (∀ y ∈ e.target, ∀ x : X,
        originalPiecewiseEDist G (i x) y = originalEDistanceTo G (range i) y ↔ x = (e.symm y).proj) ∧
      ContMDiffOn IE IF ∞ (fun y : M => (e.symm y).proj) e.target ∧
      (∀ y ∈ e.target, originalEDistanceTo G (range i) y = actualNormalMagnitude h G (e.symm y) ∧
        OriginalUniqueSmoothGeodesic G y (i (e.symm y).proj)) := by
  let V := actualNormalPrebundle h
  letI := V.totalSpaceTopology
  letI := V.toFiberBundle
  letI := V.toVectorBundle
  letI := actualNormalPrebundle_isContMDiff h
  letI := V.contMDiffVectorBundle (n := ∞) IF
  have hK : IsCompact (range i) := isCompact_range hi.continuous
  have hS := exists_actual_compact_normal_shooting_diffeomorphism h G hi (K := univ) isCompact_univ
  simp only [mem_univ, true_imp_iff] at hS
  obtain ⟨g₀,E₀,r,hr,_,hDom,hSame,hBigDisk⟩ := hS
  have hI : range i ⊆ i '' (univ : Set X) := by
    rintro _ ⟨x,rfl⟩
    exact mem_image_of_mem i (mem_univ x)
  let g : CompactNativeExponential G (range i) :=
    { domain := g₀.domain
      domain_open := g₀.domain_open
      includes_zero := fun _ hx => g₀.includes_zero (hI hx)
      toFun := g₀.toFun
      smooth := g₀.smooth
      zero_identity := fun x hx => g₀.zero_identity x (hI hx)
      agrees_with_actual_local_branch := g₀.agrees_with_actual_local_branch }
  obtain ⟨d,hd,hdf,hdR,hMin⟩ := actual_compact_all_nearest_have_short_normal_lift h hK g hr
  let D : Set NB := {z | actualNormalMagnitude h G z < d}
  let U : Set M := {y | originalEDistanceTo G (range i) y < d}
  let L := normalMetricToTangent h G
  have hL : Continuous L := (normalMetricToTangent_smooth h G).continuous
  have hD : IsOpen D :=
    isOpen_Iio.preimage (ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp
      ((originalTangentSquare_continuous G).comp hL)))
  have hDSub : D ⊆ E₀.source := by
    intro z hz
    let a := originalTangentSquare G (L z)
    have hE : ENNReal.ofReal (Real.sqrt a) < ENNReal.ofReal (Real.sqrt r) :=
      hz.trans_le hdR
    have hSqrt := (ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.2 hr)).1 hE
    apply hBigDisk z
    by_cases ha : 0 ≤ a
    · have hs := (sq_lt_sq₀ (Real.sqrt_nonneg a) (Real.sqrt_nonneg r)).2 hSqrt
      rwa [Real.sq_sqrt ha,Real.sq_sqrt hr.le] at hs
    · exact (lt_of_not_ge ha).trans hr
  have hAttain (y : M) (hy : y ∈ U) :
      ∃ x : X, originalPiecewiseEDist G (i x) y = originalEDistanceTo G (range i) y := by
    obtain ⟨q,hq,hLen,_⟩ := original_nearest_in_distance_neighborhood G hK hy
    obtain ⟨x,rfl⟩ := hq
    exact ⟨x,hLen⟩
  have hLift (y : M) (hy : y ∈ U) (x : X)
      (hx : originalPiecewiseEDist G (i x) y = originalEDistanceTo G (range i) y) :
      ∃ z : NB, z ∈ D ∧ z.proj = x ∧ E₀ z = y ∧
        originalEDistanceTo G (range i) y = actualNormalMagnitude h G z ∧
        OriginalUniqueSmoothGeodesic G y (i x) := by
    have hn : ∀ x' : X, originalPiecewiseEDist G (i x) y ≤ originalPiecewiseEDist G (i x') y := by
      intro x'
      rw [hx]
      exact iInf_le (fun q : range i => originalPiecewiseEDist G (q : M) y) ⟨i x',mem_range_self x'⟩
    obtain ⟨z,hz,_,hσ,hE,hDist,hG⟩ := hMin x y (hx.symm ▸ hy) hn
    have hzD : z ∈ D := by
      change ENNReal.ofReal (Real.sqrt (originalTangentSquare G (L z))) < d
      rw [←hDist,hx]
      exact hy
    exact ⟨z,hzD,hz,(hSame (hBigDisk z hσ)).trans hE,hx.symm.trans hDist,hG⟩
  let e := restrictActualPartialDiffeomorph E₀ hD
  have hShape := restrictActualPartialDiffeomorph_shape E₀ hD
  have hES : e.source = D := hShape.1.trans (inter_eq_right.mpr hDSub)
  have hEF : (e : NB → M) = E₀ := hShape.2.2.1
  have hEQ : EqOn e (g.toFun ∘ L) e.source := fun z hz =>
    (congrFun hEF z).trans (hSame (hDSub (hES ▸ hz)))
  have hEU : e.target = U := by
    ext y
    constructor
    · intro hy
      let z := e.symm y
      have hz : z ∈ e.source := e.toPartialEquiv.map_target hy
      have hLz : L z ∈ g.domain := hDom (hDSub (hES ▸ hz))
      have hzy : g.toFun (L z) = y := (hEQ hz).symm.trans (e.toPartialEquiv.right_inv hy)
      have hb := g.actual_competitor_length_bound hLz
      change originalPiecewiseEDist G (i z.proj) (g.toFun (L z)) ≤ actualNormalMagnitude h G z at hb
      rw [hzy] at hb
      have hxD : z ∈ D := hES ▸ hz
      have hInf : originalEDistanceTo G (range i) y ≤ originalPiecewiseEDist G (i z.proj) y :=
        iInf_le (fun q : range i => originalPiecewiseEDist G (q : M) y) ⟨i z.proj,mem_range_self z.proj⟩
      exact hInf.trans_lt (hb.trans_lt hxD)
    · intro hy
      obtain ⟨x,hx⟩ := hAttain y hy
      obtain ⟨z,hz,_,hzy,_,_⟩ := hLift y hy x hx
      have he : e z = y := (congrFun hEF z).trans hzy
      exact he ▸ e.toPartialEquiv.map_source (hES.symm ▸ hz)
  refine ⟨d,g,e,hd,hdf,hES,hEU,fun z hz => hDom (hDSub (hES ▸ hz)),hEQ,?_,?_,?_,?_⟩
  · intro x
    let z : NB := literalNormalZero x
    have hL0 : L z = tangentZero (i x) := normalMetricToTangent_zero h G x
    have hzD : z ∈ D := by
      change ENNReal.ofReal (Real.sqrt (originalTangentSquare G (L z))) < d
      rw [hL0]
      simpa [originalTangentSquare,tangentZero] using hd
    have hz : z ∈ e.source := hES.symm ▸ hzD
    refine ⟨hz,(hEQ hz).trans ?_⟩
    change g.toFun (L z) = i x
    rw [hL0,g.zero_identity _ (mem_range_self x)]
  · intro y hy x
    have hyU : y ∈ U := hEU ▸ hy
    have hIdent (x' : X)
        (hx' : originalPiecewiseEDist G (i x') y = originalEDistanceTo G (range i) y) :
        x' = (e.symm y).proj := by
      obtain ⟨z,hz,hzx,hzy,_,_⟩ := hLift y hyU x' hx'
      have he : e z = y := (congrFun hEF z).trans hzy
      have hInv := e.toPartialEquiv.left_inv (hES.symm ▸ hz)
      have hBack : e.symm y = z := he ▸ hInv
      exact hzx.symm.trans (congrArg Bundle.TotalSpace.proj hBack).symm
    refine ⟨hIdent x,?_⟩
    intro hx
    obtain ⟨x',hx'⟩ := hAttain y hyU
    exact (hx.trans (hIdent x' hx').symm).symm ▸ hx'
  · have hP : ContMDiff IN IF ∞ (Bundle.TotalSpace.proj : NB → X) :=
      Bundle.contMDiff_proj (IB := IF) (n := ∞) (E := NF)
    have hOn : ContMDiffOn IN IF ∞ (Bundle.TotalSpace.proj : NB → X) (univ : Set NB) := hP.contMDiffOn
    have hU : MapsTo (e.symm : M → NB) e.target (univ : Set NB) := fun _ _ => mem_univ _
    exact hOn.comp e.symm.contMDiffOn hU
  · intro y hy
    have hyU : y ∈ U := hEU ▸ hy
    obtain ⟨x,hx⟩ := hAttain y hyU
    obtain ⟨z,hz,hzx,hzy,hLen,hG⟩ := hLift y hyU x hx
    have he : e z = y := (congrFun hEF z).trans hzy
    have hBack : e.symm y = z := he ▸ e.toPartialEquiv.left_inv (hES.symm ▸ hz)
    rw [hBack,hzx]
    exact ⟨hLen,hG⟩


#print axioms exists_actual_compact_nearest_tube
end CannasHarness.Smooth.Ch06RiemannianCoordinates
