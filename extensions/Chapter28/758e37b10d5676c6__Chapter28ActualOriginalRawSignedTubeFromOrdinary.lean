import CannasHarness.Chapter28ActualRawSignedNativeFiber
import CannasHarness.Chapter28ActualOriginalRawFreePairing
import CannasHarness.Chapter28ActualNativeChartPrecomposition
import CannasHarness.Chapter28ActualRawMarkedTubeComparison

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold ComplexConjugate
namespace CannasHarness.Chapter28ActualOriginalRawSignedTubeFromOrdinary
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockAxisGeometry
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualNativeChartPrecomposition
open CannasHarness.Chapter28ActualRawSliceAxisWeights
open CannasHarness.Chapter28ActualOrbitTensorFromCenter
open CannasHarness.Chapter28ActualOriginalRawCenterOrientations
open CannasHarness.Chapter28ActualOriginalRawFreePairing
open CannasHarness.Chapter28ActualRawSignedFrameFlip
open CannasHarness.Chapter28ActualRawSignedNativeFiber
open CannasHarness.Chapter28ActualRawMarkedTubeComparison

variable {N I J Y E M:Type} [Fintype N] [Fintype I] [Fintype J] [DecidableEq I]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "W" => (I→ℂ)
local notation "C" => (I→Circle)
local notation "F" => (Y×W)
local notation "V" => (D×F)
local notation "X" => (L×F)
local notation "Iₓ" => 𝓘(ℝ,V)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance freeAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance mixedAtlas : ChartedSpace V X := prodChartedSpace D L F F

/-- The raw signed geometric input for the actual native local
symplectic comparison is constructed from an ordinary smooth
equivariant marked mixed orbit chart of an original toric action.
No signed slice positivity, free pairing, affine formula, or supplied
center tensor is required. The actual chart target and entire zero
orbit are preserved. This does not construct the ordinary chart at
every arbitrary original orbit. -/
theorem exists_actualOriginalRawSignedTube_from_ordinary
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (hη:ψ.IsSymplectic η) (hμ:IsMomentMap ψ η μ) (hDim:finrank ℝ E=2*Fintype.card N)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀c:C,(χ.symm c).val=integerTorusHom (fun n i↦B (Sum.inl i) n) c)
    (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (hAxis:∀l:L,(l,0)∈e.source)
    (hAct:∀(l:L)(c:C)(x:X),x∈e.source→
      (l*x.1,actualStockTransverseRotation Y c x.2)∈e.source ∧
      e (l*x.1,actualStockTransverseRotation Y c x.2)=
        ψ.action (actualBookStockFreeMonomial B l*integerTorusHom (fun n i↦B (Sum.inl i) n) c) (e x)) :
    ∃ s:I→Bool,∃ P:ActualRawMarkedStockTube (Y:=Y)
      (actualRawSignedIntegralBasis s B) (actualRawSignedRealBasis s R) ψ η,
    let B₁ := actualRawSignedIntegralBasis s B
    let R₁ := actualRawSignedRealBasis s R
    let χ₁ := χ.trans (actualRawSignedPhaseFlip s)
    (∀k:I⊕J,realIntegerLatticePoint (B₁ k)=R₁ k) ∧
    (∀c:C,(χ₁.symm c).val=integerTorusHom (fun n i↦B₁ (Sum.inl i) n) c) ∧
    P.chart.target=e.target ∧ ∀l:L,P.chart (l,0)=e (l,0) := by
  let x₀ : X := (1,0)
  let α := integerTorusHom (fun n i↦B (Sum.inl i) n)
  have hO (l:L) : e (l,0)=ψ.action (actualBookStockFreeMonomial B l) (e (1,0)) := by
    have hh := (hAct l 1 x₀ (hAxis 1)).2
    change e (l*(1:L),actualStockTransverseRotation Y 1 (0:F))=
      ψ.action (actualBookStockFreeMonomial B l*α 1) (e (1,0)) at hh
    simpa only [map_zero,map_one,mul_one] using hh
  have hA (c:C) (x:X) (hx:x∈e.source) :
      e (x.1,actualStockTransverseRotation Y c x.2)=ψ.action (α c) (e x) := by
    have hh := (hAct 1 c x hx).2
    change e (1*x.1,actualStockTransverseRotation Y c x.2)=
      ψ.action (actualBookStockFreeMonomial B 1*α c) (e x) at hh
    simpa only [map_one,one_mul] using hh
  obtain ⟨P,hP⟩ := exists_actualOriginalRawSignedFreePairing ψ η μ hη hμ B R hR hDim
    α e (hAxis 1) hO hA
  have hW := actualOriginalRawCenter_sliceWeights_and_orientation ψ η hη α e (1:L) (0:Y) (hAxis 1) hA
  obtain ⟨s,hs⟩ := hW.2.2
  let f := actualRawSignedFiberDiffeomorph (Y:=Y) (J:=J) s
  let e₁ := actualNativeChartPrecompose f e
  let B₁ := actualRawSignedIntegralBasis s B
  let R₁ := actualRawSignedRealBasis s R
  let χ₁ := χ.trans (actualRawSignedPhaseFlip s)
  let a₁ := integerTorusHom (fun n i↦B₁ (Sum.inl i) n)
  have hf0 (l:L) : f (l,0)=(l,0) := Prod.ext rfl (map_zero (actualRawSignedFiber (Y:=Y) s))
  have hSrc (x:X) : x∈e₁.source ↔ f x∈e.source := by
    rw [actualNativeChartPrecompose_source]
    rfl
  have hFree : actualBookStockFreeMonomial B₁=actualBookStockFreeMonomial B := by
    have hh : (fun n j↦B₁ (Sum.inr j) n)=(fun n j↦B (Sum.inr j) n) :=
      funext (fun n↦funext (fun j↦congrFun (actualRawSignedIntegralBasis_free s B j) n))
    exact congrArg integerTorusHom hh
  have hMon (c:C) : a₁ c=α (actualRawSignedPhaseFlip s c) :=
    actualRawSignedMonomial_same_physical s B c
  have hMove (l:L) (c:C) (x:X) :
      f (l*x.1,actualStockTransverseRotation Y c x.2)=
        (l*(f x).1,actualStockTransverseRotation Y (actualRawSignedPhaseFlip s c) (f x).2) :=
    Prod.ext rfl (actualRawSignedFiber_rotation s c x.2)
  let d : V→L[ℝ]E := mfderiv Iₓ Iₘ (e:X→M) x₀
  let d₁ : V→L[ℝ]E := mfderiv Iₓ Iₘ (e₁:X→M) x₀
  have hD (v:V) : d₁ v=d (v.1,actualRawSignedFiber s v.2) := by
    have h := actualNativeChartPrecompose_mfderiv f e x₀ ((hf0 1).symm ▸ hAxis 1)
    change d₁=(mfderiv Iₓ Iₘ (e:X→M) (f x₀):V→L[ℝ]E).comp
      (mfderiv Iₓ Iₓ (f:X→X) x₀:V→L[ℝ]V) at h
    rw [hf0 1] at h
    have hV := congrArg (fun g:V→L[ℝ]E↦g v) h
    change d₁ v=d ((mfderiv Iₓ Iₓ (f:X→X) x₀:V→L[ℝ]V) v) at hV
    rw [actualRawSignedFiberDiffeomorph_jet s x₀ v] at hV
    exact hV
  have hX : e₁ x₀=e x₀ := congrArg (fun z:X↦e z) (hf0 1)
  let T : ActualRawMarkedStockTube (Y:=Y) B₁ R₁ ψ η := {
    chart := e₁
    freePairing := P
    axis := by
      intro l
      apply (hSrc _).mpr
      rw [hf0]
      exact hAxis l
    equivariant := by
      intro l c x hx
      have h := hAct l (actualRawSignedPhaseFlip s c) (f x) ((hSrc x).mp hx)
      constructor
      · apply (hSrc _).mpr
        rw [hMove]
        exact h.1
      · change e (f (l*x.1,actualStockTransverseRotation Y c x.2))=
          ψ.action (actualBookStockFreeMonomial B₁ l*a₁ c) (e (f x))
        rw [hMove,hFree,hMon]
        exact h.2
    signed_free := by
      intro y j
      change Form.eval₂ η.form (e₁ x₀)
        (ψ.fundamental (actualStockPeriodExponentialJet (R₁ (Sum.inr j))) (e₁ x₀))
        (d₁ (0,(y,0)))=P y j
      rw [hX,actualRawSignedRealBasis_free,hD]
      have hy : actualRawSignedFiber s (y,0)=(y,(0:W)) := Prod.ext rfl (map_zero (actualRawSignedComplexFlip s))
      rw [hy]
      exact hP y j
    positive_complex := by
      intro i
      change 0<Form.eval₂ η.form (e₁ x₀) (d₁ (0,actualStockMomentAxisInclude (Y:=Y) i 1))
        (d₁ (0,actualStockMomentAxisInclude (Y:=Y) i Complex.I))
      rw [hX,hD,hD,actualRawSignedFiber_axis,actualRawSignedFiber_axis]
      have he₀ : (if s i then conj (1:ℂ) else 1)=1 := by simp
      have he₁ : (if s i then conj Complex.I else Complex.I)=(if s i then -Complex.I else Complex.I) := by
        cases s i <;> simp
      rw [he₀,he₁,actualStockMomentAxisInclude_pair,actualStockMomentAxisInclude_pair]
      have h := hs i
      rw [actualOriginalRawCenterBilinear_eval] at h
      rw [actualRawCenterAxis_apply,actualRawCenterAxis_apply] at h
      exact h
    }
  refine ⟨s,T,actualRawSignedBasis_calibrates s B R hR,?_,actualNativeChartPrecompose_target f e,?_⟩
  · intro c
    change (χ.symm ((actualRawSignedPhaseFlip s).symm c)).val=a₁ c
    rw [hMark,hMon]
    exact congrArg (fun d:C↦α d) (show (actualRawSignedPhaseFlip s).symm c=
      actualRawSignedPhaseFlip s c from rfl)
  · intro l
    change e (f (l,0))=e (l,0)
    rw [hf0]

#print axioms exists_actualOriginalRawSignedTube_from_ordinary
end CannasHarness.Chapter28ActualOriginalRawSignedTubeFromOrdinary
