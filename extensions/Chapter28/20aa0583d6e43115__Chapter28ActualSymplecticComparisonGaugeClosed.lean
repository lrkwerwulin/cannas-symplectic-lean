import CannasHarness.Chapter28ActualOriginalSelfComparisonGaugeAction
import CannasHarness.Chapter28ActualNativeHamiltonianGaugeVariation
import CannasHarness.Chapter28ActualGaugeCornerExteriorClosure

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 21000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Metric Module ContinuousAlternatingMap
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualSymplecticComparisonGaugeClosed
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualSignedChartAffineEntry
open CannasHarness.Chapter28ActualNativeMarkedTransitionTransport
open CannasHarness.Chapter28ActualStockFreeMomentCalibration
open CannasHarness.Chapter28ActualStockOverlapPairAction
open CannasHarness.Chapter28ActualStockPairGauge
open CannasHarness.Chapter28ActualStockTripleMomentImage
open CannasHarness.Chapter28ActualStockGaugeDescendedCocycle
open CannasHarness.Chapter28ActualNamedJointSquaredRadius
open CannasHarness.Chapter28ActualMixedStockMeridian
open CannasHarness.Chapter28ActualMixedStockMomentRead
open CannasHarness.Chapter28ActualOriginalStockGaugeCornerSmooth
open CannasHarness.Chapter28ActualOriginalCornerGaugeAngleLift
open CannasHarness.Chapter28ActualMarkedGaugeAnglePairing
open CannasHarness.Chapter28ActualNativeHamiltonianGaugeVariation
open CannasHarness.Chapter28ActualGaugeCornerRegularMeridian
open CannasHarness.Chapter28ActualOriginalSelfComparisonGaugeAction
open CannasHarness.Chapter28ActualGaugeCornerExteriorClosure

variable {I J N E M:Type} [Fintype I] [Fintype J] [Fintype N] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local notation "D" => CircleProductModel J
local notation "L" => (J→Circle)
local notation "F" => (J→ℝ)
local notation "W" => (I→Complex)
local notation "C" => (I→Circle)
local notation "P" => (L×C)
local notation "Uᵃ" => ((I⊕J)→ℝ)
local notation "Vᵃ" => (N→ℝ)
local notation "X" => (L×(F×W))
local notation "Iₓ" => 𝓘(ℝ,D×(F×W))
local notation "T" => PartialDiffeomorph Iₓ Iₓ X X ∞
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iᴮ" => 𝓘(ℝ,V)
local notation "Iᴬ" => 𝓘(ℝ,Vᵃ)
local notation "Y" => ActualMixedMomentCoordinates J
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local instance angleAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockAtlas : ChartedSpace (D×(F×W)) X := prodChartedSpace D L (F×W) (F×W)

/-- At a genuine smooth local section of the encoded moment, the
exact native Hamiltonian pullback identity forces the signed
marked period-one derivative to be symmetric in the true dual
moment coordinates. No abstract regularity or slope is supplied. -/
theorem actualSymplecticGauge_regularAngleSymmetry
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V)
    (hψ:ψ.IsSymplectic η) (hμ:IsMomentMap ψ η μ)
    (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (c:V) (e:Y S→M) (ℓ:Y S→Uᵃ)
    (b:M→M) (g:G) (u:Y S) (he:MDifferentiableAt 𝓘(ℝ,Y S) Iₘ e u)
    (hSec:actualStockMixedMomentEncode S R c ∘ μ ∘ e=ᶠ[𝓝 u]id)
    (hℓ:DifferentiableAt ℝ ℓ u)
    (hb:b=ᶠ[𝓝 (e u)] fun q↦ψ.action
      (g*actualStockPeriodExp (actualStockMarkedAngleVector R (ℓ (actualStockMixedMomentEncode S R c (μ q))))) q)
    (hS:Form.pullback b η.form (e u)=η.form (e u)) (v w:Y S) :
    actualStockMixedMomentReadLinear S R w (actualStockMarkedAngleTangent R (fderiv ℝ ℓ u v))=
    actualStockMixedMomentReadLinear S R v (actualStockMarkedAngleTangent R (fderiv ℝ ℓ u w)) := by
  let q := e u
  let φ := actualStockMixedMomentEncode S R c ∘ μ
  let a := actualStockMarkedAngleVector R∘ℓ∘φ
  let Lₘ := actualStockMixedMomentEncodeLinear S R
  let Kₘ := actualStockMixedMomentReadLinear S R
  let Dμ : E→L[ℝ]V := mfderiv Iₘ Iᴮ μ q
  let De : Y S→L[ℝ]E := mfderiv 𝓘(ℝ,Y S) Iₘ e u
  let Dℓ := fderiv ℝ ℓ u
  let B := actualStockMarkedAngleVector R
  let J := actualStockPeriodExponentialJet (K:=N)
  let H := (Lₘ.comp Dμ)
  let Aₗ := B.comp (Dℓ.comp H)
  have hq : φ q=u := hSec.self_of_nhds
  have hφ : HasMFDerivAt Iₘ 𝓘(ℝ,Y S) φ q H :=
    (actualStockMixedMomentEncode_hasFDerivAt S R c (μ q)).hasMFDerivAt.comp q
      (hμ.smooth.mdifferentiableAt (x:=q) (by simp)).hasMFDerivAt
  have hDe : HasMFDerivAt 𝓘(ℝ,Y S) Iₘ e u De := he.hasMFDerivAt
  have hcomp : HasMFDerivAt 𝓘(ℝ,Y S) 𝓘(ℝ,Y S) (φ∘e) u (H.comp De) := hφ.comp u hDe
  have hcomp' : HasMFDerivAt 𝓘(ℝ,Y S) 𝓘(ℝ,Y S) id u (H.comp De) :=
    hcomp.congr_of_eventuallyEq hSec.symm
  have hH (z:Y S) : H (De z)=z := by
    have h := hcomp'.mfderiv
    rw [mfderiv_id] at h
    exact (congrArg (fun t : (Y S→L[ℝ]Y S) ↦ t z) h).symm
  have hK (z:Y S) : Dμ (De z)=Kₘ z :=
    (actualStockMixedMomentReadLinear_leftInverse S R (Dμ (De z))).symm.trans
      (congrArg Kₘ (hH z))
  have hℓd : HasFDerivAt ℓ Dℓ (φ q) := hq.symm ▸ hℓ.hasFDerivAt
  have ha₁ : HasMFDerivAt Iₘ 𝓘(ℝ,Uᵃ) (ℓ∘φ) q (Dℓ.comp H) := hℓd.hasMFDerivAt.comp q hφ
  have ha : HasMFDerivAt Iₘ Iᴬ a q Aₗ := B.hasFDerivAt.hasMFDerivAt.comp q ha₁
  have hL (z:Y S) : Aₗ (De z)=B (Dℓ z) := by change B (Dℓ (H (De z)))=_;rw [hH]
  have eq := actualNativeHamiltonianGauge_pullbackEval ψ η μ hψ hμ b a g q Aₗ ha hb (De v) (De w)
  change Form.eval₂ (Form.pullback b η.form) q (De v) (De w)=Form.eval₂ η.form q (De v) (De w)+
    Dμ (De w) (J (Aₗ (De v)))-Dμ (De v) (J (Aₗ (De w))) at eq
  have hSq : Form.pullback b η.form q=η.form q := hS
  have hEval : Form.eval₂ (Form.pullback b η.form) q (De v) (De w)=Form.eval₂ η.form q (De v) (De w) :=
    congrArg (fun a : E [⋀^Fin 2]→L[ℝ]ℝ ↦ a ![De v,De w]) hSq
  have hEq := hEval.symm.trans eq
  rw [hK w,hK v,hL v,hL w] at hEq
  change Kₘ w (J (B (Dℓ v)))=Kₘ v (J (B (Dℓ w)))
  linarith only [hEq]

/-- Exact centered lift of the existing native gauge with a genuinely
closed ordinary one-form on its true relative moment neighborhood. -/
def ActualSymplecticStockCornerClosedLift
    (S:Finset I) (R:Basis (I⊕J) ℝ Vᵃ) (c:V) (δ:T) (m:X→V)
    (k:actualStockGaugePairMomentImage δ m→P) (ν:V) : Prop :=
  let p := actualStockMixedMomentEncode S R c ν
  let Rₘ := actualStockMixedMomentRead S R c
  let Yₘ := actualStockGaugePairMomentImage δ m
  p.2=0 ∧ ∃r>0,∃ε>0,
    let Q := actualJointSquaredBox (ActualCollapsedIndex S) (closedBall p.1 r) r
    let U := ball p ε∩Q
    MapsTo Rₘ U Yₘ ∧
    (∃O:Set V,IsOpen O ∧ ν∈O ∧ O∩Yₘ⊆Rₘ '' U) ∧ ∃ℓ:Y S→Uᵃ,
      ℓ p=0 ∧ ContDiffOn ℝ ∞ ℓ U ∧
      (∀u∈U,∀(hu:Rₘ u∈Yₘ)(h₀:ν∈Yₘ),k ⟨ν,h₀⟩*actualStockCornerPairPeriodExp (ℓ u)=k ⟨Rₘ u,hu⟩) ∧
      ContDiffOn ℝ ∞ (actualStockGaugeAngleForm S R ℓ) U ∧
      ∀u∈U,extDerivWithin (actualStockGaugeAngleForm S R ℓ) U u=0

/-- On the true overlap of an original equivariant, moment-preserving
symplectic self-comparison, reuse the original descended gauge.
The actual moving action and signed original Ω yield closedness
on the positive interior; a true dense interior, not an artificial
ambient extension, yields closure also at its corner walls. -/
theorem actualOriginalSymplecticSelfComparison_cornerClosedGauge
    (ψ:SmoothAction Dɢ G E M) (η:SymplecticForm E M) (μ:M→V)
    (hψ:ψ.IsSymplectic η) (hμ:IsMomentMap ψ η μ)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ Vᵃ)
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i) (H:Subgroup G) (χ:H≃*C)
    (hMark:∀a:C,(χ.symm a).val=integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (A:ActualStockMixedAffineChart F B R H (actualFullStockCharacterRepresentation I H χ.toMonoidHom)
      (ContinuousLinearEquiv.refl ℝ W) (Equiv.refl I) 1 ψ μ)
    (b:PartialDiffeomorph Iₘ Iₘ M M ∞)
    (hb:∀g:G,∀q∈b.source,ψ.action g q∈b.source ∧ b (ψ.action g q)=ψ.action g (b q))
    (hbμ:∀q∈b.source,μ (b q)=μ q)
    (hbη:∀q∈b.source,Form.pullback (b:M→M) η.form q=η.form q) :
    let δ := actualNativeMarkedTransition A.nativeChart b A.nativeChart
    let m := μ∘A.nativeChart
    let c := μ (A.nativeChart (1,0))
    ∀(g:actualStockGaugeOpen δ→P),ActualStockPairGauge δ g→
      ∀(k:actualStockGaugePairMomentImage δ m→P),ActualStockMomentGaugeDescends δ m g k→
      ∀(S:Finset I)(x:X),x∈δ.source→(∀i:I,i∈S↔x.2.2 i=0)→
      ActualSymplecticStockCornerClosedLift S R c δ m k (m x) := by
  intro δ m c g hg k hk S x hx hMask
  let ν := m x
  let s := actualStockFreeMomentCalibration R c A.coframe A.tail A.tail_smooth
  let Eₘ := actualStockMixedMomentEncode S R c
  let Rₘ := actualStockMixedMomentRead S R c
  let Yₘ := actualStockGaugePairMomentImage δ m
  let p := Eₘ ν
  have hD : δ.source⊆A.nativeChart.source := fun y hy↦
    ((actualNativeMarkedTransition_source A.nativeChart b A.nativeChart y).mp hy).1
  have hSt (a:P) (y:X) (hy:y∈δ.source) : actualStockOverlapPairAction a y∈δ.source :=
    (actualStockAffineOverlap_pairAction ψ μ ψ μ B R H χ hMark A A b hb a y hy).1
  have h := actualOriginalStockMomentGaugeCornerSmooth ψ η μ hμ B R H χ hMark A δ hD hSt g hg k hk S x hx hMask
  obtain ⟨hZero,r,hr,_,hSigned,hMap,ε,hε,_a,ℓ,_,hℓ₀,hℓ,_,hRec,_hDℓ⟩ :=
    actualStockCornerPeriodOneLift_ofCornerSmooth S R c s δ m k ν h
  let Q := actualJointSquaredBox (ActualCollapsedIndex S) (closedBall p.1 r) r
  let U := ball p ε∩Q
  let O := interior U
  let Z := actualStockMixedMeridian S s∘actualJointRootRead
  let e := A.nativeChart∘Z
  let k₀ := k ⟨ν,mem_image_of_mem m hx⟩
  obtain ⟨hZ,he,hSec⟩ := actualGaugeCornerRegularMeridian_section ψ μ B R H χ A δ hD S p r ε hr hSigned
  have hSym (u:Y S) (hu:u∈O) (v w:Y S) :
      actualStockMixedMomentReadLinear S R w (actualStockMarkedAngleTangent R (fderiv ℝ ℓ u v))=
      actualStockMixedMomentReadLinear S R v (actualStockMarkedAngleTangent R (fderiv ℝ ℓ u w)) := by
    have hO : IsOpen O := isOpen_interior
    have hG := actualOriginalSelfComparison_periodGauge_germ ψ η μ hμ B R hR H χ hMark A b hbμ S
      g hg k hk O hO ℓ k₀ (fun y hy hy'↦hRec y (interior_subset hy) hy' (mem_image_of_mem m hx))
      ⟨Z u,hZ hu⟩
    have hP : Eₘ (m (Z u))=u := hSec hu
    have hPX : Eₘ (m (Z u))∈O := by rw [hP];exact hu
    have hNear : ∀ᶠ y in 𝓝 u,y∈O := hO.mem_nhds hu
    have hComp : Eₘ∘μ∘e=ᶠ[𝓝 u]id := hNear.mono (fun _ hy↦hSec hy)
    have hLd : DifferentiableAt ℝ ℓ u := ((hℓ.differentiableOn (by simp)) u
      (interior_subset hu)).differentiableAt (mem_interior_iff_mem_nhds.mp hu)
    have hEd : MDifferentiableAt 𝓘(ℝ,Y S) Iₘ e u :=
      (he.mdifferentiableOn (by simp) u hu).mdifferentiableAt (hO.mem_nhds hu)
    have hbU : e u∈b.source := ((actualNativeMarkedTransition_source A.nativeChart b A.nativeChart
      (Z u)).mp (hZ hu)).2.1
    exact actualSymplecticGauge_regularAngleSymmetry ψ η μ hψ hμ S R c e ℓ (b:M→M)
      (actualStockOverlapPairMark B k₀) u hEd hComp hLd (hG hPX) (hbη _ hbU) v w
  obtain ⟨hs,hCl⟩ := actualStockGaugeAngleForm_closedWithin_of_interior S R p r ε hr hε hZero ℓ hℓ hSym
  refine ⟨hZero,r,hr,ε,hε,fun _ hy↦hMap hy.2,?_,ℓ,hℓ₀,hℓ,hRec,hs,hCl⟩
  obtain ⟨W₀,hW₀,hpW₀,hSmall⟩ := exists_actualJointSquaredBox_relativeNeighborhood
    (I:=ActualCollapsedIndex S) p.1 r hr
  have hEqP : (p.1,(0:ActualCollapsedIndex S→ℝ))=p := Prod.ext rfl hZero.symm
  let Oₘ := Eₘ ⁻¹' (ball p ε∩W₀)
  have hEcont := actualStockMixedMomentEncode_continuous S R c
  refine ⟨Oₘ,(isOpen_ball.inter hW₀).preimage hEcont,?_,?_⟩
  · change p∈ball p ε∩W₀
    rw [hEqP] at hpW₀
    exact ⟨mem_ball_self hε,hpW₀⟩
  · intro y hy
    have hPos : ∀j:ActualCollapsedIndex S,0≤(Eₘ y).2 j := by
      obtain ⟨w,hw,hyw⟩ := hy.2
      have hEnc := actualStockMixedMomentEncode_original ψ μ B R H χ A S w (hD hw)
      have hVal : (Eₘ y).2=(fun j:ActualCollapsedIndex S↦‖w.2.2 j.val‖^2) := by
        rw [←hyw]
        exact congrArg (fun q:Y S↦q.2) hEnc
      intro j
      rw [hVal]
      exact sq_nonneg _
    exact ⟨Eₘ y,⟨hy.1.1,hSmall ⟨hy.1.2,hPos⟩⟩,actualStockMixedMomentRead_encode S R c y⟩

#print axioms actualSymplecticGauge_regularAngleSymmetry
#print axioms actualOriginalSymplecticSelfComparison_cornerClosedGauge
end CannasHarness.Chapter28ActualSymplecticComparisonGaugeClosed
