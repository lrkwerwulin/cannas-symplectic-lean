import CannasHarness.Chapter06RiemannianThinNormalChart
import CannasHarness.Chapter06RiemannianGlobalExpTrajectory
import CannasHarness.Chapter06OpenInjectiveLocalDiffeomorph

/-! The actual normal exponential is genuinely injective on a whole
open neighborhood of the noncompact normal zero section. Nearby
shortest curves recover the actual initial vector and rule out
overlaps between distinct normal branches with the same foot. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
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
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Q" => QuotientModel E F
local notation "IT" => (ModelWithCorners.prod (𝓘(ℝ,E)) (𝓘(ℝ,E)))
variable {i : X → M} (h : NativeImmersion (F := F) (E := E) i) (G : SmoothRiemannianMetric E M)
local notation "NB" => ActualNormalTotal (F := F) (E := E) i
local notation "IN" => (ModelWithCorners.prod (𝓘(ℝ,F)) (𝓘(ℝ,Q)))

omit [IsManifold IF ∞ X] in
theorem normal_exp_injOn_at_true_closest_region (hi : Injective i)
    (g : CompactNativeExponential G (i '' (univ : Set X))) {U : Set NB}
    (hDom : U ⊆ (normalMetricToTangent h G) ⁻¹' g.domain)
    (hTrue : ∀ z ∈ U, TrueClosestNormalAt h G g z) :
    InjOn (g.toFun ∘ normalMetricToTangent h G) U := by
  let L := normalMetricToTangent h G
  let f := g.toFun ∘ L
  intro z hz w hw he
  change f z = f w at he
  obtain ⟨hNz,hLz,hUz⟩ := hTrue z hz
  obtain ⟨hNw,hLw,_⟩ := hTrue w hw
  have hSameBase : z.proj = w.proj := by
    apply (hNw z.proj).1
    change originalPiecewiseEDist G (i z.proj) (f w) = originalEDistanceTo G (range i) (f w)
    rw [← he]
    exact (hNz z.proj).2 rfl
  obtain ⟨γ,hγ,hγM,hγV⟩ := g.actual_forward_minimizer_of_equal_magnitude (hDom hz) hLz
  obtain ⟨η,hη,hηM,hηV⟩ := g.actual_forward_minimizer_of_equal_magnitude (hDom hw) hLw
  have hηM' : OriginalNormalizedMinimizer G (i z.proj) (f z) η :=
    Eq.mp (congrArg₂ (fun x y => OriginalNormalizedMinimizer G x y η)
      (congrArg i hSameBase).symm he.symm) hηM
  obtain ⟨φ,_,_,hUnique⟩ := hUz
  have hEq : EqOn γ η (Icc (0:ℝ) 1) := (hUnique γ hγM).trans (hUnique η hηM').symm
  have h0 : (0:ℝ) ∈ Ioo (-2:ℝ) 2 := by constructor <;> norm_num
  have hγ₀ : MDifferentiableAt IR IE γ 0 :=
    (hγ.contMDiffAt (isOpen_Ioo.mem_nhds h0)).mdifferentiableAt (by simp)
  have hη₀ : MDifferentiableAt IR IE η 0 :=
    (hη.contMDiffAt (isOpen_Ioo.mem_nhds h0)).mdifferentiableAt (by simp)
  apply native_metricNormal_map_injective h G hi
  exact hγV.symm.trans ((original_initial_tangent_eq_of_eqOn_unit hγ₀ hη₀ hEq).trans hηV)

theorem exists_noncompact_true_normal_open_diffeomorphism [Nonempty X] (hi : IsClosedEmbedding i)
    (g : CompactNativeExponential G (i '' (univ : Set X))) :
    let V := actualNormalPrebundle h
    letI := V.totalSpaceTopology
    letI := V.toFiberBundle
    letI := V.toVectorBundle
    letI := actualNormalPrebundle_isContMDiff h
    letI := V.contMDiffVectorBundle (n := ∞) IF
    ∃ e : PartialDiffeomorph IN IE NB M ∞,
      e.source ⊆ (normalMetricToTangent h G) ⁻¹' g.domain ∧
      EqOn e (g.toFun ∘ normalMetricToTangent h G) e.source ∧
      (∀ x : X, literalNormalZero x ∈ e.source) ∧ ∀ z ∈ e.source, TrueClosestNormalAt h G g z := by
  let V := actualNormalPrebundle h
  letI := V.totalSpaceTopology
  letI := V.toFiberBundle
  letI := V.toVectorBundle
  letI := actualNormalPrebundle_isContMDiff h
  letI := V.contMDiffVectorBundle (n := ∞) IF
  letI : Nonempty NB := ⟨literalNormalZero (Classical.choice ‹Nonempty X›)⟩
  let L := normalMetricToTangent h G
  let f := g.toFun ∘ L
  have hW (x : X) := exists_thin_true_local_normal_chart h G hi g x
  choose W hWo hW0 hWD hWT using hW
  let U := ⋃ x, W x
  have hU : IsOpen U := isOpen_iUnion hWo
  have h0 (x : X) : literalNormalZero x ∈ U := mem_iUnion.2 ⟨x,hW0 x⟩
  have hD : U ⊆ L ⁻¹' g.domain := by
    intro z hz
    obtain ⟨x,hzx⟩ := mem_iUnion.mp hz
    exact hWD x hzx
  have hLoc z (hz : z ∈ U) : IsLocalDiffeomorphAt IN IE ∞ f z := by
    obtain ⟨x,hx⟩ := mem_iUnion.mp hz
    exact (hWT x z hx).1
  have hTrue z (hz : z ∈ U) : TrueClosestNormalAt h G g z := by
    obtain ⟨x,hx⟩ := mem_iUnion.mp hz
    exact (hWT x z hx).2
  have hF : ContMDiffOn IN IE ∞ f U :=
    g.smooth.comp (normalMetricToTangent_smooth h G).contMDiffOn hD
  have hInj := normal_exp_injOn_at_true_closest_region h G hi.isEmbedding.injective g hD hTrue
  obtain ⟨e,hS,_,hEq⟩ := partialDiffeomorph_of_open_injective_local hU f hF hInj hLoc
  exact ⟨e,hS.symm ▸ hD,hS.symm ▸ hEq,fun x => hS.symm ▸ h0 x,hS.symm ▸ hTrue⟩

#print axioms normal_exp_injOn_at_true_closest_region
#print axioms exists_noncompact_true_normal_open_diffeomorphism
end CannasHarness.Smooth.Ch06RiemannianCoordinates
