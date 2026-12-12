import CannasHarness.Chapter28ActualMixedStockMomentRead

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 18500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalMixedCornerGeometry
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualStockFreeMomentCalibration
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockGaugeAttainedMoment
open CannasHarness.Chapter28ActualNamedJointSquaredRadius
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead

variable {I J N E M:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "Dɢ" => CircleProductModel N
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "G" => (N→Circle)
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "P" => (L×C)
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "Y" => ActualMixedMomentCoordinates J
local notation "T" => PartialDiffeomorph Iₓ Iₓ X X ∞
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)

variable (ψ:SmoothAction (CircleProductModel N) (N→Circle) E M)
  (μ:M→(CircleProductModel N)→L[ℝ]ℝ) (B:Basis (I⊕J) ℤ (N→ℤ))
  (R:Basis (I⊕J) ℝ (N→ℝ)) (H:Subgroup (N→Circle)) (χ:H≃*(I→Circle))
  (A:ActualStockMixedAffineChart (J→ℝ) B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
    (ContinuousLinearEquiv.refl ℝ (I→Complex)) (Equiv.refl I) 1 ψ μ)

local notation "c₀" => μ (A.nativeChart (1,0))
local notation "s₀" => actualStockFreeMomentCalibration R c₀ A.coframe A.tail A.tail_smooth
local notation "m₀" => (μ∘A.nativeChart)
local notation "K[" S "]" => actualStockMixedMeridian S s₀
local notation "Encode[" S "]" => actualStockMixedMomentEncode S R c₀
local notation "Read[" S "]" => actualStockMixedMomentRead S R c₀

/-- The original moment read of the actual signed meridian has the
input free variable and the actual squared norms of every slot
after the inverse affine free calibration. -/
theorem actualOriginalMixedMeridian_encodedMoment
    (S:Finset I) (x:Y S) (hx:K[S] x∈A.nativeChart.source) :
    Encode[S] (m₀ (K[S] x))=
      ((x.1.1,fun j:ActualUncollapsedIndex S↦‖actualStockMixedLift S x j.val‖^2),
        fun j:ActualCollapsedIndex S↦‖actualStockMixedLift S x j.val‖^2) := by
  have h0 := (s₀).apply_symm_apply ((1:L),x.1.1,actualStockMixedLift S x)
  have hf : (s₀ (K[S] x)).2.1=x.1.1 := congrArg (fun y:X↦y.2.1) h0
  have hz : (K[S] x).2.2=actualStockMixedLift S x := by
    rw [actualStockMixedMeridian,actualStockFreeMomentCalibration_inverse]
  rw [show Encode[S] (m₀ (K[S] x))=
    (((s₀ (K[S] x)).2.1,fun j:ActualUncollapsedIndex S↦‖(K[S] x).2.2 j.val‖^2),
      fun j:ActualCollapsedIndex S↦‖(K[S] x).2.2 j.val‖^2) from
      actualStockMixedMomentEncode_original ψ μ B R H χ A S (K[S] x) hx,hf,hz]

/-- Every selected sign flip preserves the literal original
physical moment whenever both actual meridian points are in the
original chart, including zero and lower-dimensional faces. -/
theorem actualOriginalMixedMeridian_moment_flip
    (S:Finset I) (x:Y S) (j:ActualCollapsedIndex S)
    (hx:K[S] x∈A.nativeChart.source) (hy:K[S] (actualJointFlip j x)∈A.nativeChart.source) :
    m₀ (K[S] (actualJointFlip j x))=m₀ (K[S] x) := by
  apply (show LeftInverse (Read[S]) (Encode[S]) from
    actualStockMixedMomentRead_encode S R c₀).injective
  rw [actualOriginalMixedMeridian_encodedMoment ψ μ B R H χ A S _ hy,
    actualOriginalMixedMeridian_encodedMoment ψ μ B R H χ A S x hx]
  refine Prod.ext (Prod.ext rfl (funext ?_)) (funext ?_)
  · intro i
    exact actualStockMixedLift_normSq_flip S j x i.val
  · intro i
    exact actualStockMixedLift_normSq_flip S j x i.val

/-- After simultaneously reading the nonnegative chosen squares,
the native meridian has exactly the reconstructed original
covector, not a model moment with a different free tail. -/
theorem actualOriginalMixedMeridian_moment_root
    (S:Finset I) (x:Y S) (hxP:x∈actualStockMixedPositiveParameters S)
    (hxZ:∀j:ActualCollapsedIndex S,0≤x.2 j)
    (hx:K[S] (actualJointRootRead x)∈A.nativeChart.source) :
    m₀ (K[S] (actualJointRootRead x))=Read[S] x := by
  apply (show LeftInverse (Read[S]) (Encode[S]) from actualStockMixedMomentRead_encode S R c₀).injective
  rw [actualOriginalMixedMeridian_encodedMoment ψ μ B R H χ A S _ hx,actualStockMixedMomentEncode_read]
  refine Prod.ext (Prod.ext rfl (funext ?_)) (funext ?_)
  · intro i
    change ‖actualStockMixedLift S (actualJointRootRead x) i.val‖^2=x.1.2 i
    rw [actualStockMixedLift_normSq_root S x hxP hxZ,actualStockMixedDeficit,dif_neg i.property]
  · intro i
    change ‖actualStockMixedLift S (actualJointRootRead x) i.val‖^2=x.2 i
    rw [actualStockMixedLift_normSq_root S x hxP hxZ,actualStockMixedDeficit,dif_pos i.property]

/-- For the exact zero-slot mask at a given actual comparison
point, its physically encoded center has genuine positive
uncollapsed parameters. The normalized signed meridian at that
center is a genuine member of the same invariant source. -/
theorem actualOriginalMixedMeridian_center
    (hInv:∀g:G,∀p:M,μ (ψ.action g p)=μ p)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (δ:T) (hD:δ.source⊆A.nativeChart.source)
    (hStable:∀a:P,∀x∈δ.source,actualStockOverlapPairAction a x∈δ.source)
    (S:Finset I) (x:X) (hx:x∈δ.source) (hMask:∀i:I,i∈S↔x.2.2 i=0) :
    let p := Encode[S] (m₀ x)
    p.2=0 ∧ p∈actualStockMixedPositiveParameters S ∧ K[S] p∈δ.source := by
  intro p
  have he := actualStockMixedMomentEncode_original ψ μ B R H χ A S x (hD hx)
  change p=(((s₀ x).2.1,fun i:ActualUncollapsedIndex S↦‖x.2.2 i.val‖^2),
    fun i:ActualCollapsedIndex S↦‖x.2.2 i.val‖^2) at he
  have hZero : p.2=0 := by
    funext i
    have hh : p.2 i=‖x.2.2 i.val‖^2 := congrArg (fun u:Y S↦u.2 i) he
    simpa only [(hMask i.val).mp i.property,norm_zero,zero_pow (by decide : (2:ℕ)≠0),Pi.zero_apply] using hh
  have hPos : p∈actualStockMixedPositiveParameters S := by
    intro i
    have hh : p.1.2 i=‖x.2.2 i.val‖^2 := congrArg (fun u:Y S↦u.1.2 i) he
    rw [hh]
    exact pow_pos (norm_pos_iff.mpr (fun h↦i.property ((hMask i.val).mpr h))) 2
  have hRoot : actualJointRootRead p=p := by
    refine Prod.ext rfl (funext ?_)
    intro i
    change Real.sqrt (p.2 i)=p.2 i
    rw [hZero]
    exact Real.sqrt_zero
  have hLift : actualStockMixedLift S p=actualStockMomentMeridian R c₀ (m₀ x) :=
    hRoot ▸ actualStockMixedLift_rootEncode S R c₀ (m₀ x)
  obtain ⟨a,ha⟩ := actualStockMomentMeridianSection_is_pairOrbit ψ μ hInv B R H χ hMark A x (hD hx)
  have hAct : K[S] p=actualStockOverlapPairAction a x := by
    change (s₀).symm (1,p.1.1,actualStockMixedLift S p)=_
    rw [hLift]
    exact ha
  exact ⟨hZero,hPos,hAct.symm ▸ hStable a x hx⟩

#print axioms actualOriginalMixedMeridian_encodedMoment
#print axioms actualOriginalMixedMeridian_moment_flip
#print axioms actualOriginalMixedMeridian_moment_root
#print axioms actualOriginalMixedMeridian_center
end CannasHarness.Chapter28ActualOriginalMixedCornerGeometry
