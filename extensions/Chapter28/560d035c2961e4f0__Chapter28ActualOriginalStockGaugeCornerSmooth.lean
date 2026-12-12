import CannasHarness.Chapter28ActualSignedMixedGaugeRead
import CannasHarness.Chapter28ActualStockGaugeDescendedCocycle

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 24500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalStockGaugeCornerSmooth
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualStockFreeMomentCalibration
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockPairGauge
open CannasHarness.Chapter28ActualStockGaugeMomentFibres
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualStockGaugeDescendedCocycle
open CannasHarness.Chapter28ActualFiniteRadiusBoxes
open CannasHarness.Chapter28ActualNamedJointSquaredRadius
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualOriginalMixedCornerGeometry
open CannasHarness.Chapter28ActualSignedMixedGaugeRead

variable {I J N:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
local notation "Dɢ" => CircleProductModel N
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "G" => (N→Circle)
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "P" => (L×C)
local notation "Aᶜ" => ((J→Complex)×(I→Complex))
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "Y" => ActualMixedMomentCoordinates J
local notation "T" => PartialDiffeomorph Iₓ Iₓ X X ∞
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold Iɢ ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)

/-- Corner smoothness of the actual embedded gauge, specified in
the genuine affine physical moment coordinates. The square box
maps inside the literal attained image and its image contains a
relative neighborhood of the indicated physical value. The
ordinary complex read is C∞ WITHIN that box and is exactly the
read of the existing Circle-valued physical-image gauge. -/
def ActualStockMomentGaugeCornerSmooth
    (S:Finset I) (R:Basis (I⊕J) ℝ (N→ℝ)) (c:V) (s:Diffeomorph Iₓ Iₓ X X ∞)
    (δ:T) (m:X→V) (k:actualStockGaugePairMomentImage δ m→P) (ν:V) : Prop :=
  let p := actualStockMixedMomentEncode S R c ν
  let Rₘ := actualStockMixedMomentRead S R c
  let Yₘ := actualStockGaugePairMomentImage δ m
  p.2=0 ∧ ∃r>0,let K₀ := closedBall p.1 r
    let Q := actualJointSquaredBox (ActualCollapsedIndex S) K₀ r
    actualJointSignedBox (ActualCollapsedIndex S) K₀ r⊆actualStockSignedGaugeWindow S s δ ∧
    MapsTo Rₘ Q Yₘ ∧
    (∃U:Set V,IsOpen U ∧ ν∈U ∧ U∩Yₘ⊆Rₘ '' Q) ∧
    ∃a:Y S→Aᶜ,ContDiffOn ℝ ∞ a Q ∧
      ∀x∈Q,∀hx:Rₘ x∈Yₘ,a x=actualStockPairGaugeComplexRead (k ⟨Rₘ x,hx⟩)

variable {E M:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]

/-- The exact selected zero set may be arbitrary, including empty
or all active slots. A common smaller box exists in the actual
signed meridian source. All collapsed signs preserve the ORIGINAL
physical moment, so the already verified whole-fibre invariance
supplies the joint evenness. The resulting square-root composite
is identified with the *existing* descended native stock gauge. -/
theorem actualOriginalStockMomentGaugeCornerSmooth_ofInvariant
    (ψ:SmoothAction Dɢ G E M) (μ:M→V) (hInv:∀g:G,∀q:M,μ (ψ.action g q)=μ q)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (δ:T) (hD:δ.source⊆A.nativeChart.source)
    (hStable:∀a:P,∀x∈δ.source,actualStockOverlapPairAction a x∈δ.source)
    (g:actualStockGaugeOpen δ→P) (hg:ActualStockPairGauge δ g)
    (k:actualStockGaugePairMomentImage δ (μ∘A.nativeChart)→P)
    (hk:ActualStockMomentGaugeDescends δ (μ∘A.nativeChart) g k)
    (S:Finset I) (x:X) (hx:x∈δ.source) (hMask:∀i:I,i∈S↔x.2.2 i=0) :
    let c := μ (A.nativeChart (1,0))
    let s := actualStockFreeMomentCalibration R c A.coframe A.tail A.tail_smooth
    let m := μ∘A.nativeChart
    ActualStockMomentGaugeCornerSmooth S R c s δ m k (m x) := by
  intro c s m
  let ν := m x
  let Eₘ := actualStockMixedMomentEncode S R c
  let Rₘ := actualStockMixedMomentRead S R c
  let p := Eₘ ν
  let K := actualStockMixedMeridian S s
  let U := actualStockSignedGaugeWindow S s δ
  let Yₘ := actualStockGaugePairMomentImage δ m
  obtain ⟨hZero,hPos,hNative⟩ := actualOriginalMixedMeridian_center ψ μ B R H χ A hInv hMark δ hD hStable
    S x hx hMask
  have hp : p∈U := ⟨hPos,hNative⟩
  let p₀ : Y S := (p.1,0)
  have hp₀ : p₀=p := Prod.ext rfl hZero.symm
  obtain ⟨d,hd,hW⟩ := Metric.isOpen_iff.mp (actualStockSignedGaugeWindow_open S s δ) p₀ (hp₀.symm ▸ hp)
  let r := d/2
  let C₀ := closedBall p.1 r
  let Q := actualJointSquaredBox (ActualCollapsedIndex S) C₀ r
  let D₀ := actualJointSignedBox (ActualCollapsedIndex S) C₀ r
  have hr : 0<r := half_pos hd
  have hD₀ : D₀⊆U := by
    change actualJointSignedBox (ActualCollapsedIndex S) (closedBall p.1 r) r⊆U
    rw [actualJointSignedBox_closedBall p.1 r hr.le]
    exact (closedBall_subset_ball (half_lt_self hd)).trans hW
  have hInt : (interior C₀).Nonempty := ⟨p.1,ball_subset_interior_closedBall (mem_ball_self hr)⟩
  let f := actualStockSignedMixedGaugeRead S s δ g
  have hf : ContDiffOn ℝ ∞ f D₀ := (actualStockSignedMixedGaugeRead_smoothOn S s δ g hg).mono hD₀
  have hEven (u:Y S) (hu:u∈D₀) (j:ActualCollapsedIndex S) :
      f (actualJointFlip j u)=f u := by
    have hu' : actualJointFlip j u∈D₀ := actualJointFlip_signed j C₀ r hu
    have hx₁ : K (actualJointFlip j u)∈δ.source := (hD₀ hu').2
    have hx₂ : K u∈δ.source := (hD₀ hu).2
    have hM := actualOriginalMixedMeridian_moment_flip ψ μ B R H χ A S u j (hD hx₂) (hD hx₁)
    have hE := actualStockPairGauge_invariant_onMomentFibres ψ μ hInv B R H χ hMark A δ hD g hg
      ⟨K (actualJointFlip j u),hx₁⟩ ⟨K u,hx₂⟩ hM
    exact (actualStockSignedMixedGaugeRead_eq S s δ g (actualJointFlip j u) hx₁).trans
      ((congrArg actualStockPairGaugeComplexRead hE).trans (actualStockSignedMixedGaugeRead_eq S s δ g u hx₂).symm)
  let a := actualJointEvenSquareRead f
  have ha : ContDiffOn ℝ ∞ a Q :=
    actualJointEvenSquareRead_smooth C₀ r hr isClosed_closedBall (convex_closedBall _ _) hInt f hf hEven
  have hRoot (u:Y S) (hu:u∈Q) : actualJointRootRead u∈U :=
    hD₀ (actualJointRootRead_mapsTo C₀ r hr.le hu)
  have hMoment (u:Y S) (hu:u∈Q) : m (K (actualJointRootRead u))=Rₘ u := by
    have hPosU : u∈actualStockMixedPositiveParameters S := (hRoot u hu).1
    have hNZ (j:ActualCollapsedIndex S) : 0≤u.2 j :=
      ((actualIntervalProduct_mem _ _ _).mp hu.2 j).1
    exact actualOriginalMixedMeridian_moment_root ψ μ B R H χ A S u hPosU hNZ (hD (hRoot u hu).2)
  have hMap : MapsTo Rₘ Q Yₘ :=
    fun u hu↦⟨K (actualJointRootRead u),(hRoot u hu).2,hMoment u hu⟩
  have hEq (u:Y S) (hu:u∈Q) (h:Rₘ u∈Yₘ) :
      a u=actualStockPairGaugeComplexRead (k ⟨Rₘ u,h⟩) := by
    let z : actualStockGaugeOpen δ := ⟨K (actualJointRootRead u),(hRoot u hu).2⟩
    have hq : actualStockGaugeMomentProjection δ m z=(⟨Rₘ u,h⟩:Yₘ) :=
      Subtype.ext (hMoment u hu)
    have he := hk.2 z
    rw [hq] at he
    exact (actualStockSignedMixedGaugeRead_eq S s δ g (actualJointRootRead u) (hRoot u hu).2).trans
      (congrArg actualStockPairGaugeComplexRead he.symm)
  refine ⟨hZero,r,hr,hD₀,hMap,?_,a,ha,hEq⟩
  obtain ⟨O,hO,hpO,hSub⟩ := exists_actualJointSquaredBox_relativeNeighborhood
    (I:=ActualCollapsedIndex S) p.1 r hr
  refine ⟨Eₘ ⁻¹' O,hO.preimage (actualStockMixedMomentEncode_continuous S R c),?_,?_⟩
  · change p ∈ O
    rw [←hp₀]
    exact hpO
  · intro v hv
    have hnn : ∀j:ActualCollapsedIndex S,0≤(Eₘ v).2 j := by
      obtain ⟨w,hw,hrw⟩ := hv.2
      have hEnc := actualStockMixedMomentEncode_original ψ μ B R H χ A S w (hD hw)
      have hVal : (Eₘ v).2=(fun j:ActualCollapsedIndex S↦‖w.2.2 j.val‖^2) := by
        rw [←hrw]
        exact congrArg (fun y:Y S↦y.2) hEnc
      intro j
      rw [hVal]
      exact sq_nonneg _
    exact ⟨Eₘ v,hSub ⟨hv.1,hnn⟩,actualStockMixedMomentRead_encode S R c v⟩

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Actual Hamiltonian original entry point. The gauge and its
descent remain the already constructed ones; the abelian moment
law supplies genuine fibre invariance. -/
theorem actualOriginalStockMomentGaugeCornerSmooth
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V) (hμ:IsMomentMap ψ η μ)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (δ:T) (hD:δ.source⊆A.nativeChart.source)
    (hStable:∀a:P,∀x∈δ.source,actualStockOverlapPairAction a x∈δ.source)
    (g:actualStockGaugeOpen δ→P) (hg:ActualStockPairGauge δ g)
    (k:actualStockGaugePairMomentImage δ (μ∘A.nativeChart)→P)
    (hk:ActualStockMomentGaugeDescends δ (μ∘A.nativeChart) g k)
    (S:Finset I) (x:X) (hx:x∈δ.source) (hMask:∀i:I,i∈S↔x.2.2 i=0) :
    let c := μ (A.nativeChart (1,0))
    let s := actualStockFreeMomentCalibration R c A.coframe A.tail A.tail_smooth
    let m := μ∘A.nativeChart
    ActualStockMomentGaugeCornerSmooth S R c s δ m k (m x) :=
  actualOriginalStockMomentGaugeCornerSmooth_ofInvariant ψ μ
    (actualOriginalMoment_invariant_of_abelian ψ η μ hμ) B R H χ hMark A δ hD hStable g hg k hk S x hx hMask

#print axioms actualOriginalStockMomentGaugeCornerSmooth_ofInvariant
#print axioms actualOriginalStockMomentGaugeCornerSmooth
end CannasHarness.Chapter28ActualOriginalStockGaugeCornerSmooth
