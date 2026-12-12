import CannasHarness.Chapter28ActualStockTwoAxisParameters
import CannasHarness.Chapter28ActualSecondSquaredRadiusPhase

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology Module Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalAffineOverlapTwoSquaredPhases
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockAffineOverlapSelectedAxis
open CannasHarness.Chapter28ActualStockSelectedAxisParameters
open CannasHarness.Chapter28ActualStockTwoAxisParameters
open CannasHarness.Chapter28ActualEvenSquaredRadius
open CannasHarness.Chapter28ActualCircleSingularRadialFactor
open CannasHarness.Chapter28ActualTwoSquaredRadiusPhase
open CannasHarness.Chapter28ActualSecondSquaredRadiusPhase

section Pair
variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "X" => TwoComplexParameters P
local notation "Y" => TwoSquareParameters P

/-- Both genuine phases on the same closed two-radius corner, with
the explicit full within-derivatives of the composed meridian
lifts. The second includes the actual coordinate-swap derivative. -/
def ActualTwoSquaredPhasesOn (C:Set P) (r:ℝ) (f₁ f₂:X→Complex) : Prop :=
  let Q := twoSquaredRadiusBox C r r
  let a := actualTwoSquaredPhase C r r f₁
  let b := actualSecondSquaredPhase C r r f₂
  ContDiffOn ℝ ∞ a Q ∧ ContDiffOn ℝ ∞ b Q ∧
  (∀x∈Q,‖a x‖=1 ∧ ‖b x‖=1 ∧
    HasFDerivWithinAt a
      (actualEvenSquareLiftJet (squaredRadiusBox C r) r (actualTwoSignedPhase C r r f₁)
        (actualSquareRootRead x)) Q x ∧
    HasFDerivWithinAt b
      ((actualEvenSquareLiftJet (squaredRadiusBox C r) r
        (actualTwoSignedPhase C r r (f₂∘actualTwoComplexSwap))
        (actualSquareRootRead (actualTwoSquareSwap x))).comp actualTwoSquareSwap) Q x) ∧
  (∀x∈twoComplexRadiusBox C r r,actualTwoSquaredRead x∈Q ∧
    f₁ x=x.2*a (actualTwoSquaredRead x) ∧ f₂ x=x.1.2*b (actualTwoSquaredRead x))

theorem actualTwoSquaredPhases_onBox (C:Set P) (r:ℝ) (hr:0<r)
    (hCl:IsClosed C) (hCv:Convex ℝ C) (hInt:(interior C).Nonempty) (f₁ f₂:X→Complex)
    (hf₁:ContDiffOn ℝ ∞ f₁ (twoComplexRadiusBox C r r))
    (hf₂:ContDiffOn ℝ ∞ f₂ (twoComplexRadiusBox C r r))
    (hRot₁:∀a:Circle,∀x∈twoComplexRadiusBox C r r,
      f₁ (actualTwoFirstRotation a x)=(a:Complex)*f₁ x ∧ f₂ (actualTwoFirstRotation a x)=f₂ x)
    (hRot₂:∀a:Circle,∀x∈twoComplexRadiusBox C r r,
      f₁ (actualTwoSecondRotation a x)=f₁ x ∧ f₂ (actualTwoSecondRotation a x)=(a:Complex)*f₂ x)
    (hRad:∀x∈twoComplexRadiusBox C r r,‖f₁ x‖=‖x.2‖ ∧ ‖f₂ x‖=‖x.1.2‖) :
    ActualTwoSquaredPhasesOn C r f₁ f₂ := by
  have hE₁ : ActualCircleRotationEquivariantOn f₁ (twoComplexRadiusBox C r r) :=
    fun a x hx↦(hRot₁ a x hx).1
  have hI₁ (a:Circle) (x:X) (hx:x∈twoComplexRadiusBox C r r) : f₁ (actualTwoSecondRotation a x)=f₁ x :=
    (hRot₂ a x hx).1
  obtain ⟨ha,hDa⟩ := actualTwoSquaredPhase_smooth_with_jet C r r hr hr hCl hCv hInt f₁ hf₁ hE₁ hI₁
  obtain ⟨hb,hDb,hUb,hFb⟩ := actualSecondSquaredPhase_spec C r r hr hr hCl hCv hInt f₂ hf₂
    (fun a x hx↦(hRot₂ a x hx).2) (fun a x hx↦(hRot₁ a x hx).2) (fun x hx↦(hRad x hx).2)
  refine ⟨ha,hb,?_,?_⟩
  · intro x hx
    exact ⟨actualTwoSquaredPhase_unit C r r hr hr hCl hCv hInt f₁ hf₁ hE₁ (fun u hu↦(hRad u hu).1) x hx,
      hUb x hx,hDa x hx,hDb x hx⟩
  · intro x hx
    exact ⟨actualTwoSquaredRead_mapsTo C r r hx,
      actualTwoSquaredPhase_factor C r r hr hr hCl hCv hInt f₁ hf₁ hE₁ hI₁ x hx,hFb x hx⟩
end Pair

variable {I J:Type} [Fintype I] [Fintype J] [DecidableEq I]
local notation "L" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "X" => (L×(F×W))
local notation "Dₓ" => (D×(F×W))
local notation "Iₓ" => 𝓘(ℝ,Dₓ)
local notation "P₂" => StockTwoAxisParameters J
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace Dₓ X := prodChartedSpace D L (F×W) (F×W)

/-- Choose one native parameter box inside the genuine transition's
source, with the two original independent circles rotating their
own selected coordinates and keeping the other selected coordinate
fixed. Squaring both radii does not change that actual overlap. -/
theorem exists_actualStockNativeOverlapTwoSquaredPhases
    (δ:PartialDiffeomorph Iₓ Iₓ X X ∞) (i j:I) (h:j≠i)
    (hRot:∀x∈δ.source,∀a:Circle,
      (actualStockSingleRotate i a x∈δ.source ∧
        δ (actualStockSingleRotate i a x)=actualStockSingleRotate i a (δ x)) ∧
      (actualStockSingleRotate j a x∈δ.source ∧
        δ (actualStockSingleRotate j a x)=actualStockSingleRotate j a (δ x)))
    (hRad:∀x∈δ.source,‖(δ x).2.2 i‖=‖x.2.2 i‖ ∧ ‖(δ x).2.2 j‖=‖x.2.2 j‖)
    (x₀:X) (hx₀:x₀∈δ.source) (hZero₁:x₀.2.2 i=0) (hZero₂:x₀.2.2 j=0) :
    let p := actualStockTwoAxisRead i j h x₀.1 x₀
    let K := actualStockTwoAxisInsert i j h x₀.1
    ∃r>0,let Box := closedBall p r
      twoComplexRadiusBox Box r r⊆actualStockTwoAxisInput i j h x₀.1 ∧
      MapsTo K (twoComplexRadiusBox Box r r) δ.source ∧
      ActualTwoSquaredPhasesOn Box r (fun x↦(δ (K x)).2.2 i) (fun x↦(δ (K x)).2.2 j) := by
  let E := TwoComplexParameters (P₂ i j h)
  let p := actualStockTwoAxisRead i j h x₀.1 x₀
  let K := actualStockTwoAxisInsert i j h x₀.1
  let V := actualStockTwoAxisInput i j h x₀.1
  let U := V∩K ⁻¹' δ.source
  let f₁ : E→Complex := fun x↦(δ (K x)).2.2 i
  let f₂ : E→Complex := fun x↦(δ (K x)).2.2 j
  have hV : IsOpen V := actualStockTwoAxisInput_open i j h x₀.1
  have hK : ContMDiffOn 𝓘(ℝ,E) Iₓ ∞ K V := actualStockTwoAxisInsert_smoothOn i j h x₀.1
  have hU : IsOpen U := hK.continuousOn.isOpen_inter_preimage hV δ.open_source
  have hId : K ((p,0),0)=x₀ := by
    have hh := actualStockTwoAxisInsert_recovers i j h x₀
    rw [hZero₁,hZero₂] at hh
    exact hh
  have hp : ((p,(0:Complex)),(0:Complex))∈U := by
    refine ⟨actualStockTwoAxisInput_center i j h x₀ 0 0,?_⟩
    change K ((p,0),0)∈δ.source
    rw [hId]
    exact hx₀
  have hM : ContMDiffOn 𝓘(ℝ,E) Iₓ ∞ (δ∘K) U :=
    δ.contMDiffOn_toFun.comp (hK.mono inter_subset_left) inter_subset_right
  have hf₁ : ContDiffOn ℝ ∞ f₁ U :=
    ((actualStockNativeAxisEvaluation_smooth (J:=J) i).comp_contMDiffOn hM).contDiffOn
  have hf₂ : ContDiffOn ℝ ∞ f₂ U :=
    ((actualStockNativeAxisEvaluation_smooth (J:=J) j).comp_contMDiffOn hM).contDiffOn
  have hT₁ (a:Circle) (x:E) (hx:x∈U) :
      f₁ (actualTwoFirstRotation a x)=(a:Complex)*f₁ x ∧ f₂ (actualTwoFirstRotation a x)=f₂ x := by
    have he : δ (K (actualTwoFirstRotation a x))=actualStockSingleRotate i a (δ (K x)) :=
      (congrArg (δ:X→X) (actualStockTwoAxisInsert_rotate_first i j h x₀.1 a x)).trans
        ((hRot (K x) hx.2 a).1.2)
    constructor
    · change (δ (K (actualTwoFirstRotation a x))).2.2 i=(a:Complex)*(δ (K x)).2.2 i
      rw [he,actualStockSingleRotate_read]
    · change (δ (K (actualTwoFirstRotation a x))).2.2 j=(δ (K x)).2.2 j
      rw [he,actualStockSingleRotate_other h]
  have hT₂ (a:Circle) (x:E) (hx:x∈U) :
      f₁ (actualTwoSecondRotation a x)=f₁ x ∧ f₂ (actualTwoSecondRotation a x)=(a:Complex)*f₂ x := by
    have he : δ (K (actualTwoSecondRotation a x))=actualStockSingleRotate j a (δ (K x)) :=
      (congrArg (δ:X→X) (actualStockTwoAxisInsert_rotate_second i j h x₀.1 a x)).trans
        ((hRot (K x) hx.2 a).2.2)
    constructor
    · change (δ (K (actualTwoSecondRotation a x))).2.2 i=(δ (K x)).2.2 i
      rw [he,actualStockSingleRotate_other (Ne.symm h)]
    · change (δ (K (actualTwoSecondRotation a x))).2.2 j=(a:Complex)*(δ (K x)).2.2 j
      rw [he,actualStockSingleRotate_read]
  have hN (x:E) (hx:x∈U) : ‖f₁ x‖=‖x.2‖ ∧ ‖f₂ x‖=‖x.1.2‖ := by
    have he := hRad (K x) hx.2
    exact ⟨he.1.trans (congrArg norm (actualStockTwoAxisInsert_read_first i j h x₀.1 x)),
      he.2.trans (congrArg norm (actualStockTwoAxisInsert_read_second i j h x₀.1 x))⟩
  obtain ⟨d,hd,hB⟩ := Metric.isOpen_iff.mp hU ((p,0),0) hp
  let r := d/2
  let Box := closedBall p r
  have hr : 0<r := half_pos hd
  have hBox : twoComplexRadiusBox Box r r⊆U := by
    change (closedBall p r×ˢclosedBall (0:Complex) r)×ˢclosedBall (0:Complex) r⊆U
    rw [closedBall_prod_same,closedBall_prod_same]
    exact (closedBall_subset_ball (half_lt_self hd)).trans hB
  have hInt : (interior Box).Nonempty := ⟨p,ball_subset_interior_closedBall (mem_ball_self hr)⟩
  refine ⟨r,hr,fun _ hx↦(hBox hx).1,fun _ hx↦(hBox hx).2,?_⟩
  exact actualTwoSquaredPhases_onBox Box r hr isClosed_closedBall (convex_closedBall _ _) hInt f₁ f₂
    (hf₁.mono hBox) (hf₂.mono hBox) (fun a x hx↦hT₁ a x (hBox hx))
    (fun a x hx↦hT₂ a x (hBox hx)) (fun x hx↦hN x (hBox hx))

variable {N E M E' M':Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace M'] [ChartedSpace E' M']
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "C" => (I→Circle)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N

/-- Actual simultaneous two-axis phase data on the real transition
of two original signed affine charts. Both rotation laws and both
radius laws come from the original marked data. No relative
extension outside this common corner or global glue is input or
claimed. -/
theorem exists_actualOriginalAffineOverlapTwoSquaredPhases
    (ψ:SmoothAction Dɢ G E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (ψ':SmoothAction Dɢ G E' M') (μ':M'→Dɢ→L[ℝ]ℝ)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (A':ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ' μ')
    (b:PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E') M M' ∞)
    (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ'.action g (b q))
    (hbμ:∀q∈b.source,μ' (b q)=μ q) (i j:I) (h:j≠i)
    (hCenter₁:let ξ := actualStockPeriodExponentialJet (R (Sum.inl i))
      μ (A.nativeChart (1,0)) ξ=μ' (A'.nativeChart (1,0)) ξ)
    (hCenter₂:let ξ := actualStockPeriodExponentialJet (R (Sum.inl j))
      μ (A.nativeChart (1,0)) ξ=μ' (A'.nativeChart (1,0)) ξ)
    (x₀:X) (hx₀:x₀∈(actualNativeMarkedTransition A.nativeChart b A'.nativeChart).source)
    (hZero₁:x₀.2.2 i=0) (hZero₂:x₀.2.2 j=0) :
    let δ := actualNativeMarkedTransition A.nativeChart b A'.nativeChart
    let p := actualStockTwoAxisRead i j h x₀.1 x₀
    let K := actualStockTwoAxisInsert i j h x₀.1
    ∃r>0,let Box := closedBall p r
      twoComplexRadiusBox Box r r⊆actualStockTwoAxisInput i j h x₀.1 ∧
      MapsTo K (twoComplexRadiusBox Box r r) δ.source ∧
      ActualTwoSquaredPhasesOn Box r (fun x↦(δ (K x)).2.2 i) (fun x↦(δ (K x)).2.2 j) := by
  let δ := actualNativeMarkedTransition A.nativeChart b A'.nativeChart
  have hI := actualStockAffineOverlap_selectedAxis_laws ψ μ ψ' μ' B R H χ hMark A A' b hb hbμ i hCenter₁
  have hJ := actualStockAffineOverlap_selectedAxis_laws ψ μ ψ' μ' B R H χ hMark A A' b hb hbμ j hCenter₂
  exact exists_actualStockNativeOverlapTwoSquaredPhases δ i j h
    (fun x hx a↦⟨(hI x hx).1 a,(hJ x hx).1 a⟩)
    (fun x hx↦⟨(hI x hx).2,(hJ x hx).2⟩) x₀ hx₀ hZero₁ hZero₂

#print axioms actualTwoSquaredPhases_onBox
#print axioms exists_actualStockNativeOverlapTwoSquaredPhases
#print axioms exists_actualOriginalAffineOverlapTwoSquaredPhases
end CannasHarness.Chapter28ActualOriginalAffineOverlapTwoSquaredPhases
