import CannasHarness.Chapter30ActualNativeBasicFixedClock
import CannasHarness.Chapter30ActualFreeNativePrincipalPullback

/-! Each actual fixed-time equivariant physical lift descends on the
literal original orbit quotients. Their independently constructed
native quotient atlases give genuine smoothness in both directions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
noncomputable section
open Set Function Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualBasicBand
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch30ActualCrossWindow
open Ch30ActualRankOneRechart Ch30ActualSliceLevelAtlas Ch30ActualTransverseTube Ch30ActualLiteralImageLevelOrbitQuotient
open CannasHarness.Chapter29StandardCircleProductManifold

variable {K : Type} [Fintype K] {M : Type} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "D" => CircleProductModel K
local notation "G" => (K→Circle)
local notation "TD" => (D→L[ℝ]ℝ)
local notation "ES" => RealCoordinates (2*n)
local notation "EL" => ActualStandardLevelCoordinates ES TD
local notation "EF" => RealCoordinates (2*actualFreeReducedHalfDimension K n)
local notation "IS" => 𝓘(ℝ,ES)
local notation "IL" => 𝓘(ℝ,EL)
local notation "IF" => 𝓘(ℝ,EF)
local instance actualNativeLayerCircleCharts : ChartedSpace D G := standardCircleProductChartedSpace K
variable {ψ : SmoothAction (CircleProductModel K) (K→Circle) (RealCoordinates (2*n)) M}
  {w : SymplecticForm (RealCoordinates (2*n)) M} {μ : M→(CircleProductModel K→L[ℝ]ℝ)}
  (hμ : IsMomentMap ψ w μ)
local notation:max "L(" a ")" => ActualNativeFixedLevel μ (a:TD)
local notation:max "Q(" a ")" => ActualOriginalLiteralMomentOrbitSpace μ hμ (a:TD)
local notation:max "p(" a ")" => actualOriginalLiteralFixedLevelOrbitClass μ hμ (a:TD)

/-- Surjectivity is for the literal full orbit quotient of the level. -/
theorem actual_original_native_level_orbit_class_surjective (a : TD) :
    Surjective p(a) := by
  letI := actualOriginalLiteralFixedLevelAction μ hμ a
  intro q
  obtain ⟨y,hy⟩ := Quotient.exists_rep q
  exact ⟨y,hy⟩

/-- Ordinary quotient lift on the actual orbit relation, not a
chosen correspondence between unrelated quotients. -/
def actualNativeOriginalLevelOrbitMap (a b : TD)
    (f : L(a)→L(b))
    (hf : ∀ (g : G) (x : L(a)), (f (actualOriginalFreeLevelAction hμ a (g,x))).val=
      ψ.action g (f x).val) : Q(a)→Q(b) := by
  letI := actualOriginalLiteralFixedLevelAction μ hμ a
  refine Quotient.lift (p(b) ∘ f) ?_
  intro x y h
  change x ∈ MulAction.orbit G y at h
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp h
  have h' : actualOriginalFreeLevelAction hμ a (g,y)=x :=
    Subtype.ext (congrArg Subtype.val hg)
  exact ((actual_original_literal_fixed_level_orbit_class_eq_iff μ hμ b (f y) (f x)).mpr
    ⟨g,by rw [← hf g y,h']⟩).symm

theorem actual_native_original_level_orbit_map_class (a b : TD)
    (f : L(a)→L(b))
    (hf : ∀ (g : G) (x : L(a)), (f (actualOriginalFreeLevelAction hμ a (g,x))).val=
      ψ.action g (f x).val) (x : L(a)) :
    actualNativeOriginalLevelOrbitMap hμ a b f hf (p(a) x)=p(b) (f x) := rfl

variable [T2Space M] (hω : ψ.IsSymplectic w)

theorem actual_original_native_level_orbit_descended_smooth (a b : TD)
    (hRa : ∀ x : L(a),Surjective (show ES→L[ℝ]TD from mfderiv IS 𝓘(ℝ,TD) μ x.val))
    (hFa : ∀ x : L(a),ψ.stabilizer x.val=⊥)
    (hRb : ∀ x : L(b),Surjective (show ES→L[ℝ]TD from mfderiv IS 𝓘(ℝ,TD) μ x.val))
    (hFb : ∀ x : L(b),ψ.stabilizer x.val=⊥) :
    letI := actualOriginalRegularLevelChartedSpace hμ a hRa
    letI := actualOriginalRegularLevelChartedSpace hμ b hRb
    letI := actualFreeOriginalQuotientChartedSpace hμ a hω hRa hFa
    letI := actualFreeOriginalQuotientChartedSpace hμ b hω hRb hFb
    ∀ (f : L(a)→L(b)) (g : Q(a)→Q(b)), ContMDiff IL IL ∞ f →
      (∀ x,g (p(a) x)=p(b) (f x)) → ContMDiff IF IF ∞ g := by
  letI := actualOriginalRegularLevelChartedSpace hμ a hRa
  letI := actualOriginalRegularLevelChartedSpace hμ b hRb
  letI := actualFreeOriginalQuotientChartedSpace hμ a hω hRa hFa
  letI := actualFreeOriginalQuotientChartedSpace hμ b hω hRb hFb
  intro f g hf he q
  let A := actualFreeOriginalQuotientPatchAt hμ a hω hRa hFa q
  let T := A.principalDiffeomorph hRa hω hFa
  have hq : q∈A.val.openImage :=
    (congrArg (fun V : Set Q(a)=>q∈V) A.chart_source).mp
      (actual_free_original_quotient_patchAt_mem hμ a hω hRa hFa q)
  let u : A.val.openImage := ⟨q,hq⟩
  let s : A.val.openImage→L(a) := fun y=>(T (1,y)).val
  have hs : ContMDiff IF IL ∞ s :=
    contMDiff_subtype_val.comp (T.contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  have hp := actual_original_free_principal_projection_smooth hμ b hω hRb hFb
  have hgs : (fun y : A.val.openImage=>g y.val)=p(b) ∘ f ∘ s := by
    funext y
    change g y.val=p(b) (f (s y))
    rw [← he (s y),A.principalDiffeomorph_class hRa hω hFa (1,y)]
  have hlocal : ContMDiff IF IF ∞ (fun y : A.val.openImage=>g y.val) :=
    hgs.symm ▸ hp.comp (hf.comp hs)
  exact contMDiffAt_subtype_iff.mp (hlocal u)

section RankOne
variable [Unique K] (c : CircleProductModel K→L[ℝ]ℝ)
  (hR : ∀ x : ActualNativeFixedLevel μ c, Surjective (show RealCoordinates (2*n)→L[ℝ]
    (CircleProductModel K→L[ℝ]ℝ) from
      mfderiv 𝓘(ℝ,RealCoordinates (2*n)) 𝓘(ℝ,CircleProductModel K→L[ℝ]ℝ) μ x.val))
  (hFree : ∀ x : ActualNativeFixedLevel μ c,ψ.stabilizer x.val=⊥)
local notation "ν" => actualRankOneOriginalCenteredClock μ c
local notation "CFlow" => ActualTubeStockCompleteFlow ψ ν
local notation:max "Clock(" C ")" => BookNativeMomentClock (ContDiffBump.rIn (ActualTubeStockCompleteFlow.bump (C:CFlow)))
local notation:max "level(" t ")" => Homeomorph.symm (actualRankOneOriginalCenteredDual c) (t : ℝ)
local notation "rankAt" => actual_rank_one_proper_flow_layer_rank hμ c

omit [T2Space M] in
include hμ hFree in
theorem actual_original_rank_one_flow_layer_free (C : CFlow) (t : Clock(C)) :
    ∀ x : L(level(t.val)),ψ.stabilizer x.val=⊥ := by
  intro x
  have hx := (actual_rank_one_original_tube_clock_level c x.val t.val).mpr x.property
  let y : bookNativeActualMomentBand ν (actual_rank_one_original_tube_clock_smooth hμ c).continuous C.bump.rIn :=
    ⟨x.val,by change ν x.val∈Ioo _ _; rw [hx]; exact t.property⟩
  exact actual_rank_one_proper_flow_band_original_free hμ c C hFree y

theorem actual_original_rank_one_inverse_flow_layer_equivariance (C : CFlow) (t : Clock(C))
    (g : G) (x : L(level(t.val))) :
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualOriginalRegularLevelChartedSpace hμ (level(t.val)) (rankAt C t)
    let F := actualRankOneOriginalFlowLayerDiffeomorph hμ c hR C t
    F.symm (actualOriginalFreeLevelAction hμ (level(t.val)) (g,x))=
      actualOriginalFreeLevelAction hμ c (g,F.symm x) := by
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualOriginalRegularLevelChartedSpace hμ (level(t.val)) (rankAt C t)
  apply Subtype.ext
  change C.flow.eval (ψ.action g x.val,-t.val)=ψ.action g (C.flow.eval (x.val,-t.val))
  exact C.equivariantFlow g x.val (-t.val)

/-- Native diffeomorphism from the original reference orbit quotient
to the actual orbit quotient of the literal moment level at the given
signed clock, with no new topology or smooth structure. -/
def actualRankOneOriginalFlowLayerQuotientDiffeomorph (C : CFlow) (t : Clock(C)) :
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actualFreeOriginalQuotientChartedSpace hμ (level(t.val)) hω (rankAt C t)
      (actual_original_rank_one_flow_layer_free hμ c hFree C t)
    Diffeomorph IF IF Q(c) (Q(level(t.val))) ∞ := by
  let a := level(t.val)
  let hRt := rankAt C t
  let hFt := actual_original_rank_one_flow_layer_free hμ c hFree C t
  letI := actualOriginalRegularLevelChartedSpace hμ c hR
  letI := actualOriginalRegularLevelChartedSpace hμ a hRt
  letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
  letI := actualFreeOriginalQuotientChartedSpace hμ a hω hRt hFt
  let F := actualRankOneOriginalFlowLayerDiffeomorph hμ c hR C t
  let f := actualNativeOriginalLevelOrbitMap hμ c a F
    (fun g x=>congrArg Subtype.val (actual_rank_one_proper_flow_layer_equivariant hμ c hR C t g x))
  let g := actualNativeOriginalLevelOrbitMap hμ a c F.symm
    (fun b y=>congrArg Subtype.val (actual_original_rank_one_inverse_flow_layer_equivariance hμ c hR C t b y))
  have hf (x : L(c)) : f (p(c) x)=p(a) (F x) := rfl
  have hg (y : L(a)) : g (p(a) y)=p(c) (F.symm y) := rfl
  refine ⟨⟨f,g,?_,?_⟩,
    actual_original_native_level_orbit_descended_smooth hμ hω c a hR hFree hRt hFt F f F.contMDiff hf,
    actual_original_native_level_orbit_descended_smooth hμ hω a c hRt hFt hR hFree F.symm g F.symm.contMDiff hg⟩
  · intro q
    obtain ⟨x,rfl⟩ := actual_original_native_level_orbit_class_surjective hμ c q
    rw [hf,hg,F.symm_apply_apply]
  · intro q
    obtain ⟨y,rfl⟩ := actual_original_native_level_orbit_class_surjective hμ a q
    rw [hg,hf,F.apply_symm_apply]

theorem actual_rank_one_original_flow_layer_quotient_class (C : CFlow) (t : Clock(C)) (x : L(c)) :
    let a := level(t.val)
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualOriginalRegularLevelChartedSpace hμ a (rankAt C t)
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actualFreeOriginalQuotientChartedSpace hμ a hω (rankAt C t)
      (actual_original_rank_one_flow_layer_free hμ c hFree C t)
    actualRankOneOriginalFlowLayerQuotientDiffeomorph hμ hω c hR hFree C t (p(c) x)=
      p(a) (actualRankOneOriginalFlowLayerDiffeomorph hμ c hR C t x) := rfl

theorem actual_rank_one_original_flow_layer_quotient_inverse_class
    (C : CFlow) (t : Clock(C)) (y : L(level(t.val))) :
    let a := level(t.val)
    letI := actualOriginalRegularLevelChartedSpace hμ c hR
    letI := actualOriginalRegularLevelChartedSpace hμ a (rankAt C t)
    letI := actualFreeOriginalQuotientChartedSpace hμ c hω hR hFree
    letI := actualFreeOriginalQuotientChartedSpace hμ a hω (rankAt C t)
      (actual_original_rank_one_flow_layer_free hμ c hFree C t)
    (actualRankOneOriginalFlowLayerQuotientDiffeomorph hμ hω c hR hFree C t).symm (p(a) y)=
      p(c) ((actualRankOneOriginalFlowLayerDiffeomorph hμ c hR C t).symm y) := rfl
end RankOne

#print axioms actual_original_native_level_orbit_class_surjective
#print axioms actualNativeOriginalLevelOrbitMap
#print axioms actual_native_original_level_orbit_map_class
#print axioms actual_original_native_level_orbit_descended_smooth
#print axioms actual_original_rank_one_flow_layer_free
#print axioms actual_original_rank_one_inverse_flow_layer_equivariance
#print axioms actualRankOneOriginalFlowLayerQuotientDiffeomorph
#print axioms actual_rank_one_original_flow_layer_quotient_class
#print axioms actual_rank_one_original_flow_layer_quotient_inverse_class
end CannasHarness.Smooth.Ch30ActualBasicBand
