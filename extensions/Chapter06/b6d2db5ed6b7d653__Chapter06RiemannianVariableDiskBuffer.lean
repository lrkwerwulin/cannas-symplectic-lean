import CannasHarness.Chapter06ContinuousDecayingRadius
import CannasHarness.Chapter06RiemannianNormalMetricDisk
import CannasHarness.Chapter06RiemannianCompactNearestProjection

/-! Simultaneously shrink the normal domain and the ambient target by a
genuine positive continuous metric magnitude radius tending to zero at
infinity. The ambient buffer will make the exact foot-radius target
global rather than imposing a separate membership condition. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxSynthPendingDepth 6
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology TopologicalSpace Bundle Manifold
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
variable {i : X → M} (h : NativeImmersion (F := F) (E := E) i) (G : SmoothRiemannianMetric E M)
local notation "NB" => ActualNormalTotal (F := F) (E := E) i
local notation "NF" => ActualNormalFiber (F := F) (E := E) i

theorem original_two_short_steps_in_open (G : SmoothRiemannianMetric E M)
    {p : M} {W : Set M} (hW : IsOpen W) (hp : p ∈ W) :
    ∃ r > (0:ℝ), ∀ x y : M, originalPiecewiseEDist G p x < ENNReal.ofReal r →
      originalPiecewiseEDist G x y < ENNReal.ofReal r → y ∈ W := by
  obtain ⟨a,ha,hWa⟩ := (originalPiecewiseEDist_nhds_basis G p).mem_iff.1 (hW.mem_nhds hp)
  obtain ⟨r,_,hr,hrA⟩ := ENNReal.lt_iff_exists_real_btwn.1 ha
  have hR : 0 < r := ENNReal.ofReal_pos.1 hr
  let d : ℝ := r / 3
  have hd : 0 < d := by dsimp [d]; positivity
  have hdA : ENNReal.ofReal d + ENNReal.ofReal d < a := by
    rw [←ENNReal.ofReal_add hd.le hd.le]
    apply LT.lt.trans _ hrA
    apply (ENNReal.ofReal_lt_ofReal_iff hR).2
    dsimp [d]
    linarith
  refine ⟨d,hd,?_⟩
  intro x y hx hy
  exact hWa ((originalPiecewiseEDist_triangle G p x y).trans_lt ((ENNReal.add_lt_add hx hy).trans hdA))

theorem exists_decaying_true_normal_disk_and_ambient_buffer [SecondCountableTopology X]
    (hi : IsEmbedding i) {D : Set NB} {W : Set M} (hW : IsOpen W) (hIW : range i ⊆ W)
    (hD : letI := (actualNormalPrebundle h).totalSpaceTopology; IsOpen D)
    (hZ : ∀ x : X, literalNormalZero x ∈ D) :
    ∃ ε : X → ℝ, Continuous ε ∧ (∀ x, 0 < ε x) ∧ Tendsto ε (cocompact X) (𝓝 0) ∧
      (∀ z : NB, actualNormalMagnitude h G z < ENNReal.ofReal (ε z.proj) → z ∈ D) ∧
      (∀ (x : X) (y : M), originalPiecewiseEDist G (i x) y < ENNReal.ofReal (ε x) → y ∈ W) := by
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace F X
  letI : MetrizableSpace X := by
    letI : EMetricSpace M := originalRiemannianEMetric G
    exact hi.metrizableSpace
  let V := actualNormalPrebundle h
  letI := V.totalSpaceTopology
  letI := V.toFiberBundle
  letI := V.toVectorBundle
  letI := actualNormalPrebundle_isContMDiff h
  letI := V.contMDiffVectorBundle (n := ∞) IF
  let u : X → NB := literalNormalZero
  have hu : Continuous u := Bundle.Trivialization.continuous_zeroSection ℝ
  have hLocal (p : X) :
      ∃ (U : Set X) (r : ℝ), IsOpen U ∧ p ∈ U ∧ 0 < r ∧
        (∀ z : NB, z.proj ∈ U → actualNormalMagnitude h G z < ENNReal.ofReal r → z ∈ D) ∧
        ∀ (x : X) (y : M), x ∈ U → originalPiecewiseEDist G (i x) y < ENNReal.ofReal r → y ∈ W := by
    obtain ⟨b,hb,hB⟩ := original_two_short_steps_in_open G hW (hIW (mem_range_self p))
    let C : Set X := u ⁻¹' D ∩ {x | originalPiecewiseEDist G (i p) (i x) < ENNReal.ofReal b}
    have hD' : IsOpen D := hD
    have hCo : IsOpen C := (hD'.preimage hu).inter (isOpen_Iio.preimage
      ((originalPiecewiseEDist_continuous G).comp (continuous_const.prodMk hi.continuous)))
    have hpC : p ∈ C := by
      refine ⟨hZ p,?_⟩
      change originalPiecewiseEDist G (i p) (i p) < ENNReal.ofReal b
      simpa only [originalPiecewiseEDist_self] using ENNReal.ofReal_pos.2 hb
    obtain ⟨K,hK,hpK,hKC⟩ := exists_compact_subset hCo hpC
    obtain ⟨s,hs,hSK⟩ := normal_metricDisk_near_compact h G hi hK hD
      (fun _ hx => (hKC hx).1)
    let r := min b (Real.sqrt s)
    have hr : 0 < r := lt_min hb (Real.sqrt_pos.2 hs)
    refine ⟨interior K,r,isOpen_interior,hpK,hr,?_,?_⟩
    · intro z hz hlt
      let a := originalTangentSquare G (normalMetricToTangent h G z)
      have hSlt : Real.sqrt a < Real.sqrt s := (ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.2 hs)).1
        (hlt.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
      apply hSK z (interior_subset hz)
      by_cases ha : 0 ≤ a
      · have hq := (sq_lt_sq₀ (Real.sqrt_nonneg a) (Real.sqrt_nonneg s)).2 hSlt
        rwa [Real.sq_sqrt ha,Real.sq_sqrt hs.le] at hq
      · exact (lt_of_not_ge ha).trans hs
    · intro x y hx hy
      exact hB (i x) y (hKC (interior_subset hx)).2 (hy.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  choose U r hU hpU hr hUD hUW using hLocal
  obtain ⟨ε,hε,hεpos,hDecay,hcover⟩ := exists_continuous_decaying_open_cover_radius U r hU hr
    (fun p => ⟨p,hpU p⟩)
  refine ⟨ε,hε,hεpos,hDecay,?_,?_⟩
  · intro z hz
    obtain ⟨p,hp,hrp⟩ := hcover z.proj
    exact hUD p z hp (hz.trans_le (ENNReal.ofReal_le_ofReal hrp.le))
  · intro x y hy
    obtain ⟨p,hp,hrp⟩ := hcover x
    exact hUW p x y hp (hy.trans_le (ENNReal.ofReal_le_ofReal hrp.le))

theorem actual_variable_normal_disk_isOpen (ε : X → ℝ) (hε : Continuous ε) :
    let V := actualNormalPrebundle h
    letI := V.totalSpaceTopology
    IsOpen {z : NB | actualNormalMagnitude h G z < ENNReal.ofReal (ε z.proj)} := by
  let V := actualNormalPrebundle h
  letI := V.totalSpaceTopology
  letI := V.toFiberBundle
  letI := V.toVectorBundle
  letI := actualNormalPrebundle_isContMDiff h
  letI := V.contMDiffVectorBundle (n := ∞) IF
  have hL : Continuous (normalMetricToTangent h G) := (normalMetricToTangent_smooth h G).continuous
  have hMag : Continuous (actualNormalMagnitude h G) :=
    ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp ((originalTangentSquare_continuous G).comp hL))
  have hp : Continuous (Bundle.TotalSpace.proj : NB → X) := FiberBundle.continuous_proj (F := Q) (E := NF)
  exact isOpen_lt hMag (ENNReal.continuous_ofReal.comp (hε.comp hp))

#print axioms original_two_short_steps_in_open
#print axioms exists_decaying_true_normal_disk_and_ambient_buffer
#print axioms actual_variable_normal_disk_isOpen
end CannasHarness.Smooth.Ch06RiemannianCoordinates
