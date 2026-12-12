import CannasHarness.Chapter28ActualPhysicalGaugeAnchorLift
import CannasHarness.Chapter28ActualRelativePhysicalBump
import CannasHarness.Chapter28ActualNativePhysicalSymplecticGauge

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 7200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativeSupportedPhysicalGauge
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualPhysicalGeneratingPotentialTransport
open CannasHarness.Chapter28ActualPhysicalGaugeAngleEquiv
open CannasHarness.Chapter28ActualPhysicalGaugeWithinGradient
open CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph
open CannasHarness.Chapter28ActualNativePhysicalSymplecticGauge
open CannasHarness.Chapter28ActualPhysicalGaugeAnchorLift
open CannasHarness.Chapter28ActualRelativePhysicalBump

variable {N E M:Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "D" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (D→L[ℝ]ℝ)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "T" => PartialDiffeomorph Iₘ Iₘ M M ∞
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- Results on the SAME original domain U. The stationary property
is off the literal closed support of the physical bump, so also
holds on a spatial neighborhood at every such point of U. -/
structure ActualNativeSupportedPhysicalGauge
    (ψ:SmoothAction D G E M) (η:SymplecticForm E M) (ν:M→V)
    (P Q W:Set V) (f:V→ℝ) (C:G) (q:V) (U:Set M) where
  cutoff : V→ℝ
  plateau : Set V
  gauge : T
  cutoff_smooth : ContDiff ℝ ∞ cutoff
  support_compact : IsCompact (tsupport cutoff)
  support_inside : tsupport cutoff⊆W
  plateau_open : IsOpen plateau
  center_mem : q∈plateau
  plateau_inside : plateau⊆W
  cutoff_one : EqOn cutoff (fun _↦1) plateau
  scalar_smooth : ContDiffOn ℝ ∞ (fun v↦cutoff v*actualPhysicalGaugeAbsorbedScalar f q C v) P
  checked : ActualNativePhysicalSymplecticGauge ψ η ν P
    (fun v↦cutoff v*actualPhysicalGaugeAbsorbedScalar f q C v) 1 U gauge
  agrees_on_plateau : ∀y∈U,ν y∈plateau→gauge y=actualNativePhysicalGaugeMap ψ ν Q f C y
  stationary : ∀y∈U,ν y∉tsupport cutoff→gauge y=y

/-- Construct the true supported original symplectic gauge on U,
without extending f smoothly beyond Q and without dropping its
possibly nontrivial anchor phase before multiplication by the bump. -/
theorem exists_actualNativeSupportedPhysicalGauge
    (ψ:SmoothAction D G E M) (η:SymplecticForm E M) (ν:M→V)
    (hψ:ψ.IsSymplectic η) (hν:IsMomentMap ψ η ν)
    (P Q W:Set V) (hP:Convex ℝ P) (hi:(interior P).Nonempty)
    (hQ:UniqueDiffOn ℝ Q) (hW:IsOpen W) (hWQ:P∩W⊆Q)
    (f:V→ℝ) (hf:ContDiffOn ℝ ∞ f Q) (C:G) (q:V) (hq:q∈W)
    (U:Set M) (hU:IsOpen U) (hG:∀g:G,∀x∈U,ψ.action g x∈U) (hUP:MapsTo ν U P) :
    Nonempty (ActualNativeSupportedPhysicalGauge ψ η ν P Q W f C q U) := by
  obtain ⟨χ,O,hχ,hO,hqO,hOW,hK,hS,h1⟩ := exists_actualRelativePhysicalBump W hW q hq
  let F := actualPhysicalGaugeAbsorbedScalar f q C
  let g := fun v↦χ v*F v
  have hF : ContDiffOn ℝ ∞ F Q := actualPhysicalGaugeAbsorbedScalar_contDiffOn Q f q C hf
  have hg : ContDiffOn ℝ ∞ g P := actualRelativePhysicalBump_contDiffOn P Q W hW hWQ χ F hχ hS hF
  have hu := uniqueDiffOn_convex hP hi
  obtain ⟨B,hB⟩ := exists_actualNativePhysicalSymplecticGauge ψ η ν hψ hν P hP hi g hg 1 U hU hG hUP
  refine ⟨⟨χ,O,B,hχ,hK,hS,hO,hqO,hOW,h1,hg,hB,?_,?_⟩⟩
  · intro y hy hyo
    let v := ν y
    have hv := hUP hy
    have hvq : v∈Q := hWQ ⟨hv,hOW hyo⟩
    have hfD := (hF.differentiableOn (by simp) v hvq).hasFDerivWithinAt
    have hgD := actualRelativePhysicalBump_hasFDerivWithinAt_plateau P Q O hO
      (fun _ h↦hWQ ⟨h.1,hOW h.2⟩) χ F h1 v hv hyo _ hfD
    have hA : actualPhysicalGaugeAngle P g v=actualPhysicalGaugeAngle Q F v := by
      unfold actualPhysicalGaugeAngle
      rw [Function.comp_apply,Function.comp_apply,hgD.fderivWithin (hu _ hv)]
    have he := actualPhysicalGaugeAbsorbedScalar_phase Q f q C v (hQ _ hvq)
      (hf.differentiableOn (by simp) v hvq)
    rw [congrFun hB.forward y]
    change ψ.action (1*actualStockPeriodExp (actualPhysicalGaugeAngle P g v)) y=
      ψ.action (C*actualStockPeriodExp (actualPhysicalGaugeAngle Q f v)) y
    rw [one_mul,hA,he]
  · intro y hy hs
    let v := ν y
    have hd := (actualRelativePhysicalBump_hasFDerivAt_off_support χ F v hs).hasFDerivWithinAt (s:=P)
    have ha : actualPhysicalGaugeAngle P g v=(0:N→ℝ) := by
      change (actualOriginalPhysicalAngleEquiv (N:=N)).symm (fderivWithin ℝ g P v)=0
      rw [hd.fderivWithin (hu _ (hUP hy)),_root_.map_zero]
    rw [congrFun hB.forward y]
    change ψ.action (1*actualStockPeriodExp (actualPhysicalGaugeAngle P g v)) y=y
    rw [ha,actualStockPeriodExp_zero,mul_one,ψ.one]

#print axioms exists_actualNativeSupportedPhysicalGauge
end CannasHarness.Chapter28ActualNativeSupportedPhysicalGauge
