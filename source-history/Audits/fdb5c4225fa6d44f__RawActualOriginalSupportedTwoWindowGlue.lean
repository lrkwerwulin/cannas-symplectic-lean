import CannasHarness.Chapter28ActualOriginalSupportedCechGauge
import CannasHarness.Chapter28ActualOriginalSupportedTwoWindowGlue

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped ContDiff Manifold Topology
namespace RawActualOriginalSupportedTwoWindowGlue
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeOriginalAffineSignedChart
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualNativeStockPositiveFree
open CannasHarness.Chapter28ActualNativeSaturatedComparisonAlgebra
open CannasHarness.Chapter28ActualNativeComparisonAtlas
open CannasHarness.Chapter28ActualThreeMarkMomentOverlap
open CannasHarness.Chapter28ActualMarkedNativeCechWalkDomain
open CannasHarness.Chapter28ActualCrossMarkedNativeCechPhases
open CannasHarness.Chapter28ActualOriginalChartGaugePhysicalPotential
open CannasHarness.Chapter28ActualCrossMarkedNativeCechPhysicalCorner
open CannasHarness.Chapter28ActualCrossMarkedNativeCechNormalized
open CannasHarness.Chapter28ActualPhysicalGeneratingPotentialTransport
open CannasHarness.Chapter28ActualPhysicalGaugeWithinGradient
open CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph
open CannasHarness.Chapter28ActualNativePhysicalSymplecticGauge
open CannasHarness.Chapter28ActualOriginalSupportedCechGauge
open CannasHarness.Chapter28ActualNativeSupportedPhysicalGauge
open CannasHarness.Chapter28ActualOriginalSupportedTwoWindowGlue
open CannasHarness.Chapter28ActualPhysicalGaugeAnchorLift

local notation "I₀" => Fin 1
local notation "I₁" => Fin 2
local notation "I₂" => Fin 3
local notation "J₀" => Fin 2
local notation "J₁" => Fin 1
local notation "J₂" => Fin 0
local notation "N" => Fin 3
local notation "Dɢ" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (Dɢ→L[ℝ]ℝ)
local instance ambientAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,Dɢ) ∞ G := standardCircleProductIsManifold N
local notation "D₀" => CircleProductModel J₀
local notation "L₀" => (J₀→Circle)
local notation "F₀" => (J₀→ℝ)
local notation "W₀" => (I₀→Complex)
local notation "X₀" => ActualGaugeStockSpace I₀ J₀
local instance angleAtlas₀ : ChartedSpace D₀ L₀ := standardCircleProductChartedSpace J₀
local instance stockAtlas₀ : ChartedSpace (D₀×(F₀×W₀)) X₀ := prodChartedSpace D₀ L₀ (F₀×W₀) (F₀×W₀)
local notation "D₁" => CircleProductModel J₁
local notation "L₁" => (J₁→Circle)
local notation "F₁" => (J₁→ℝ)
local notation "W₁" => (I₁→Complex)
local notation "X₁" => ActualGaugeStockSpace I₁ J₁
local instance angleAtlas₁ : ChartedSpace D₁ L₁ := standardCircleProductChartedSpace J₁
local instance stockAtlas₁ : ChartedSpace (D₁×(F₁×W₁)) X₁ := prodChartedSpace D₁ L₁ (F₁×W₁) (F₁×W₁)
local notation "D₂" => CircleProductModel J₂
local notation "L₂" => (J₂→Circle)
local notation "F₂" => (J₂→ℝ)
local notation "W₂" => (I₂→Complex)
local notation "X₂" => ActualGaugeStockSpace I₂ J₂
local instance angleAtlas₂ : ChartedSpace D₂ L₂ := standardCircleProductChartedSpace J₂
local instance stockAtlas₂ : ChartedSpace (D₂×(F₂×W₂)) X₂ := prodChartedSpace D₂ L₂ (F₂×W₂) (F₂×W₂)

variable {E F M P:Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P] [ChartedSpace F P]
  [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ P] [CompactSpace P]

/-- Actual origin of the cutoff and the pasted map, with three
independent marks of ranks one, two and three.  The ordinary
physical cuts are explicitly formed from the proven plateau and two
disjoint open pieces; the whole new seam, not just the anchor,
lies in the plateau. -/
theorem raw_actualSupportedGauge_pastes_two_original_windows
    (a:G→M→M) (Ω:Form E M 2) (μ:M→V)
    (φ:SmoothAction Dɢ G F P) (ζ:SymplecticForm F P) (ν:P→V)
    (hφ:φ.IsSymplectic ζ) (hν:IsMomentMap φ ζ ν)
    (hConv:Convex ℝ (range ν)) (hInt:(interior (range ν)).Nonempty)
    (S:ActualNativeComparisonAtlas (Fin 3) a φ.action μ ν Ω ζ.form)
    (A₀:ActualOriginalFullMarkedStockGaugeChart I₀ J₀ φ ν)
    (A₁:ActualOriginalFullMarkedStockGaugeChart I₁ J₁ φ ν)
    (A₂:ActualOriginalFullMarkedStockGaugeChart I₂ J₂ φ ν)
    (hR₀:∀i:I₀⊕J₀,realIntegerLatticePoint (A₀.lattice i)=A₀.realBasis i)
    (hR₁:∀i:I₁⊕J₁,realIntegerLatticePoint (A₁.lattice i)=A₁.realBasis i)
    (hR₂:∀i:I₂⊕J₂,realIntegerLatticePoint (A₂.lattice i)=A₂.realBasis i)
    (x:P) (hx:x∈actualMarkedNativeCechWalkDomain A₀.affine.nativeChart A₁.affine.nativeChart A₂.affine.nativeChart
      (S.transition 0 1) (S.transition 1 2) (S.transition 0 2))
    (hFiber:∀y:P,ν y=ν x→∃g:G,φ.action g x=y) :
    let q := ν x
    ∃(Q W:Set V) (f:V→ℝ) (C:G)
      (H:ActualNativeSupportedPhysicalGauge φ ζ ν (range ν) Q W f C q univ),
      IsOpen W ∧ q∈W ∧ H.gauge x=φ.action C x ∧ f q=0 ∧ H.gauge.source=univ ∧ H.gauge.target=univ ∧
      IsCompact (tsupport H.cutoff) ∧
      (∀y:P,ν y∉tsupport H.cutoff→H.gauge y=y) ∧
      (∀L R:Set V,IsOpen L→IsOpen R→Disjoint L R→
        let O₀ := S.windows 0∩(H.plateau∪L)
        let O₁ := S.windows 1∩(H.plateau∪R)
        ∃e:PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,F) M P ∞,
          ActualNativeSaturatedComparison a φ.action μ ν Ω ζ.form (O₀∪O₁) e ∧
          EqOn e (H.gauge∘S.arrows 0) (μ ⁻¹' O₀) ∧ EqOn e (S.arrows 1) (μ ⁻¹' O₁) ∧
          (∃z:M,μ z∈O₀∩O₁ ∧ z∈e.source ∧ S.arrows 0 z=x ∧ e z=S.arrows 1 z) ∧
          ∀z:M,μ z∈O₀→μ z∉tsupport H.cutoff→e z=S.arrows 0 z) := by
  intro q
  obtain ⟨Q,W,f,C,H,hWo,hqW,_,hEq,hCx,hf⟩ := exists_actualOriginalCechSupportedGauge φ ζ ν A₀ A₁ A₂
    S 0 1 2 hφ hν hConv hInt hR₀ hR₁ hR₂ x hx hFiber
  refine ⟨Q,W,f,C,H,hWo,hqW,hCx,hf,H.checked.source_eq,H.checked.target_eq,
    H.support_compact,fun y hy↦H.stationary y (mem_univ _) hy,?_⟩
  intro L R hL hR hD O₀ O₁
  have hv := ((S.transition_checked 0 1).source_iff x).mp hx.1.2.1
  have hxt : x∈(S.arrows 0).target := ((S.checked 0).target_iff x).mpr hv.1
  let z := (S.arrows 0).symm x
  have hz : S.arrows 0 z=x := (S.arrows 0).right_inv hxt
  have hμ : μ z=q := (S.checked 0).inverse_moment x hxt
  have hz₀ : μ z∈O₀ := hμ.symm ▸ ⟨hv.1,Or.inl H.center_mem⟩
  have hz₁ : μ z∈O₁ := hμ.symm ▸ ⟨hv.2,Or.inl H.center_mem⟩
  have hSeam : range μ∩(O₀∩O₁)⊆H.plateau := by
    intro v hp
    rcases hp.2.1.2 with h|hl
    · exact h
    rcases hp.2.2.2 with h|hr
    · exact h
    exact ((Set.disjoint_left.mp hD) hl hr).elim
  obtain ⟨e,he,he₀,he₁,hs,hm,hOff⟩ := exists_actualNativeSupportedGauge_glueTwoWindows
    φ ζ ν hν S 0 1 H hEq (H.plateau∪L) (H.plateau∪R) (H.plateau_open.union hL)
    (H.plateau_open.union hR) hSeam z hz₀ hz₁
  exact ⟨e,he,he₀,he₁,⟨z,⟨hz₀,hz₁⟩,hs,hz,hm⟩,hOff⟩

/-- A nontrivial physical phase really stays in the scalar lift;
the calibration cannot collapse every anchor to zero. -/
theorem raw_actualAnchorPhase_nontrivial (C:G) (h:C≠1) :
    actualPhysicalGaugeAnchorAngle C≠(0:N→ℝ) := by
  intro he
  apply h
  rw [←actualPhysicalGaugeAnchorAngle_exp C,he,actualStockPeriodExp_zero]

#print axioms raw_actualSupportedGauge_pastes_two_original_windows
#print axioms raw_actualAnchorPhase_nontrivial
end RawActualOriginalSupportedTwoWindowGlue
