import CannasHarness.Chapter28ActualOriginalCalibratedStockGauge

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockGaugeAttainedMoment
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockAffineOverlapSelectedAxis
open CannasHarness.Chapter28ActualStockFreeMomentCalibration
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockPairGauge
open CannasHarness.Chapter28ActualStockGaugeMomentFibres
open CannasHarness.Chapter28ActualOriginalCalibratedStockGauge

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N]
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "P" => (L×C)
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "T" => PartialDiffeomorph Iₓ Iₓ X X ∞
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)

omit [Fintype I] [Fintype J] in
/-- Real nonnegative representatives of the original active moment
deficits. The expression exists everywhere, but is a section only
on the genuine attained moment image. -/
def actualStockMomentMeridian (R:Basis (I⊕J) ℝ (N→ℝ)) (c ν:V) : W :=
  fun i↦(Real.sqrt (c (actualStockPeriodExponentialJet (R (Sum.inl i))) -
    ν (actualStockPeriodExponentialJet (R (Sum.inl i)))):Complex)

omit [Fintype I] [Fintype J] in
theorem actualStockMomentMeridian_continuous (R:Basis (I⊕J) ℝ (N→ℝ)) (c:V) :
    Continuous (actualStockMomentMeridian R c) := by
  apply continuous_pi
  intro i
  let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
  exact Complex.ofRealCLM.continuous.comp
    (Real.continuous_sqrt.comp (continuous_const.sub (ContinuousLinearMap.apply ℝ ℝ ξ).continuous))

/-- The actual normalized meridian uses the inverse *affine*
calibration, so the free offset and tail are restored. It is
continuous, not presumed smooth in the moment variable at zero. -/
def actualStockMomentMeridianSection (R:Basis (I⊕J) ℝ (N→ℝ)) (c:V)
    (Φ:F≃L[ℝ]F) (τ:W→V) (hτ:ContDiff ℝ ∞ τ) (ν:V) : X :=
  (actualStockFreeMomentCalibration R c Φ τ hτ).symm
    (1,actualStockFreeMomentRead R ν,actualStockMomentMeridian R c ν)

theorem actualStockMomentMeridianSection_continuous (R:Basis (I⊕J) ℝ (N→ℝ)) (c:V)
    (Φ:F≃L[ℝ]F) (τ:W→V) (hτ:ContDiff ℝ ∞ τ) :
    Continuous (actualStockMomentMeridianSection R c Φ τ hτ) :=
  (actualStockFreeMomentCalibration R c Φ τ hτ).symm.contMDiff_toFun.continuous.comp
    (continuous_const.prodMk ((actualStockFreeMomentRead R).continuous.prodMk
      (actualStockMomentMeridian_continuous R c)))

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]

/-- At every attained value, the literal square-root section is
an actual rotation of the original witness in the same chart,
even at the fully collapsed point. This proves its membership
in any genuinely invariant subset of that chart. -/
theorem actualStockMomentMeridianSection_is_pairOrbit
    (ψ:SmoothAction Dɢ G E M) (μ:M→V)
    (hInv:∀g:G,∀q:M,μ (ψ.action g q)=μ q)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀t:C,(χ.symm t).val=integerTorusHom (fun n i↦B (Sum.inl i) n) t)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (x:X) (hx:x∈A.nativeChart.source) :
    let c := μ (A.nativeChart (1,0))
    let m := μ∘A.nativeChart
    ∃a:P,actualStockMomentMeridianSection R c A.coframe A.tail A.tail_smooth (m x)=
      actualStockOverlapPairAction a x := by
  intro c m
  let z := actualStockMomentMeridian R c (m x)
  let y : X := (1,x.2.1,z)
  have hNorm (i:I) : ‖x.2.2 i‖=‖y.2.2 i‖ := by
    let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
    have hr : m x ξ=c ξ-‖x.2.2 i‖^2 := actualStockAffineChart_selectedMoment ψ μ B R H χ A i x hx
    have hR : c ξ-m x ξ=‖x.2.2 i‖^2 := by rw [hr]; ring
    change ‖x.2.2 i‖=‖(Real.sqrt (c ξ-m x ξ):Complex)‖
    rw [hR,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨a,ha⟩ := exists_actualStockPair_to_sameNorm x y hNorm
  let u := actualStockOverlapPairAction a x
  obtain ⟨hu,hAct⟩ := actualStockAffineChart_pairAction ψ μ B R H χ hMark A a x hx
  have hμ : m u=m x :=
    (congrArg μ hAct).trans (hInv (actualStockOverlapPairMark B a) (A.nativeChart x))
  let S := actualStockFreeMomentCalibration R c A.coframe A.tail A.tail_smooth
  have hF : (S u).2.1=actualStockFreeMomentRead R (m x) :=
    (actualStockFreeMomentCalibration_eq_original ψ μ B R H χ A u hu).trans
      (congrArg (actualStockFreeMomentRead R) hμ)
  have hY : u=y := ha
  have hh : S u=(1,actualStockFreeMomentRead R (m x),z) := by
    refine Prod.ext ?_ (Prod.ext hF ?_)
    · change u.1=(1:L)
      exact congrArg (@Prod.fst L (F×W)) hY
    · change u.2.2=z
      exact congrArg (fun w:X↦w.2.2) hY
  refine ⟨a,?_⟩
  exact (congrArg (S.symm:X→X) hh).symm.trans (S.symm_apply_apply u)

/-- A continuous right inverse on the exact attained image of
the actual overlap. The entire stock action is stable there, so
this section genuinely lands back in the actual comparison
source, not just somewhere in the ambient free model. -/
theorem exists_actualStockMomentSection_onAttainedImage
    (ψ:SmoothAction Dɢ G E M) (μ:M→V)
    (hInv:∀g:G,∀q:M,μ (ψ.action g q)=μ q)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀t:C,(χ.symm t).val=integerTorusHom (fun n i↦B (Sum.inl i) n) t)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (δ:T) (hS:δ.source⊆A.nativeChart.source)
    (hStable:∀a:P,∀x∈δ.source,actualStockOverlapPairAction a x∈δ.source) :
    let m := μ∘A.nativeChart
    let Y := m '' δ.source
    ∃s:Y→actualStockGaugeOpen δ,Continuous s ∧ ∀q:Y,m (s q).1=q.1 := by
  intro m Y
  let c := μ (A.nativeChart (1,0))
  let f := actualStockMomentMeridianSection R c A.coframe A.tail A.tail_smooth
  have hF (q:Y) : f q.1∈δ.source ∧ m (f q.1)=q.1 := by
    obtain ⟨x,hx,hv⟩ := q.property
    obtain ⟨a,ha⟩ := actualStockMomentMeridianSection_is_pairOrbit ψ μ hInv B R H χ hMark A x (hS hx)
    have hA : f q.1=actualStockOverlapPairAction a x := hv ▸ ha
    obtain ⟨_,he⟩ := actualStockAffineChart_pairAction ψ μ B R H χ hMark A a x (hS hx)
    refine ⟨hA.symm ▸ hStable a x hx,?_⟩
    exact (congrArg m hA).trans ((congrArg μ he).trans
      ((hInv (actualStockOverlapPairMark B a) (A.nativeChart x)).trans hv))
  let s : Y→actualStockGaugeOpen δ := fun q↦⟨f q.1,(hF q).1⟩
  exact ⟨s,((actualStockMomentMeridianSection_continuous R c A.coframe A.tail A.tail_smooth).comp
    continuous_subtype_val).subtype_mk (fun q↦(hF q).1),fun q↦(hF q).2⟩

/-- The actual native stock gauge descends **continuously** to the
literal original attained physical moment image, including all
faces. This is a local-image statement, not a smooth corner
extension or a global gluing assertion. -/
theorem exists_actualStockGaugeOnAttainedMoment
    (ψ:SmoothAction Dɢ G E M) (μ:M→V)
    (hInv:∀g:G,∀q:M,μ (ψ.action g q)=μ q)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀t:C,(χ.symm t).val=integerTorusHom (fun n i↦B (Sum.inl i) n) t)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (δ:T) (hS:δ.source⊆A.nativeChart.source)
    (hStable:∀a:P,∀x∈δ.source,actualStockOverlapPairAction a x∈δ.source)
    (g:actualStockGaugeOpen δ→P) (hg:ActualStockPairGauge δ g) :
    let m := μ∘A.nativeChart
    let Y := m '' δ.source
    ∃k:Y→P,Continuous k ∧ ∀x:actualStockGaugeOpen δ,k ⟨m x.1,mem_image_of_mem m x.property⟩=g x := by
  intro m Y
  obtain ⟨s,hs,hSec⟩ := exists_actualStockMomentSection_onAttainedImage ψ μ hInv B R H χ hMark A δ hS hStable
  refine ⟨g∘s,hg.smooth.continuous.comp hs,?_⟩
  intro x
  let q : Y := ⟨m x.1,mem_image_of_mem m x.property⟩
  exact actualStockPairGauge_invariant_onMomentFibres ψ μ hInv B R H χ hMark A δ hS g hg (s q) x (hSec q)

#print axioms actualStockMomentMeridian_continuous
#print axioms actualStockMomentMeridianSection_continuous
#print axioms actualStockMomentMeridianSection_is_pairOrbit
#print axioms exists_actualStockMomentSection_onAttainedImage
#print axioms exists_actualStockGaugeOnAttainedMoment
end CannasHarness.Chapter28ActualStockGaugeAttainedMoment
