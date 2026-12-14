import CannasHarness.Chapter28ActualPhysicalPotentialPeriodCalibration
import CannasHarness.Chapter28ActualCompatiblePhysicalPotentialBlend
import CannasHarness.Chapter28ActualNativePhysicalSymplecticGauge
import CannasHarness.Chapter28ActualRelativePhysicalBump
import CannasHarness.Chapter28ActualNativeTargetSupportedComposition

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter28ActualNativeJoinedPhysicalPotential
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualPhysicalGaugeAngleEquiv
open CannasHarness.Chapter28ActualPhysicalGaugeWithinGradient
open CannasHarness.Chapter28ActualPhysicalPotentialPeriodCalibration
open CannasHarness.Chapter28ActualCompatiblePhysicalPotentialBlend
open CannasHarness.Chapter28ActualCompactPhysicalBumpCover
open CannasHarness.Chapter28ActualRelativePhysicalBump
open CannasHarness.Chapter28ActualNativePhysicalGaugeDiffeomorph
open CannasHarness.Chapter28ActualNativePhysicalSymplecticGauge
open CannasHarness.Chapter28ActualNativeTargetSupportedComposition

variable {N E M:Type} [Fintype N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "D" => CircleProductModel N
local notation "G" => (N→Circle)
local notation "V" => (D→L[ℝ]ℝ)
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance ambientManifold : IsManifold 𝓘(ℝ,D) ∞ G := standardCircleProductIsManifold N

/-- One genuine supported original gauge obtained from two
compatible, potentially overlapping physical branches. -/
structure ActualNativeJoinedPhysicalPotential
    (ψ:SmoothAction D G E M) (η:SymplecticForm E M) (ν:M→V)
    (U₀ U₁ K:Set V) (f₀ f₁:V→ℝ) (C₀ C₁:G) (q:V) where
  pair : ActualAlignedPhysicalPotentialPair (range ν) U₀ U₁ f₀ f₁ C₀ C₁ q
  blend : ActualCompatiblePhysicalBlend (range ν) U₀ U₁ K pair.left pair.right
  cutoff : V→ℝ
  plateau : Set V
  cutoff_smooth : ContDiff ℝ ∞ cutoff
  plateau_open : IsOpen plateau
  plate_covers : K⊆plateau
  plate_inside : plateau⊆blend.window
  cutoff_one : EqOn cutoff (fun _↦1) plateau
  cutoff_inside : tsupport cutoff⊆blend.window
  smooth_scalar : ContDiffOn ℝ ∞ (fun v↦cutoff v*blend.scalar v) (range ν)
  joined : ActualNativeTargetSupportedGauge ψ.action ν η.form
  support_eq : joined.physicalSupport=tsupport cutoff
  generator_eq : (joined.gauge:M→M)=actualNativePhysicalGaugeMap ψ ν (range ν)
    (fun v↦cutoff v*blend.scalar v) 1
  agrees_left : EqOn joined.gauge (actualNativePhysicalGaugeMap ψ ν (range ν∩U₀) f₀ C₀)
    (ν ⁻¹' (plateau∩U₀))
  agrees_right : EqOn joined.gauge (actualNativePhysicalGaugeMap ψ ν (range ν∩U₁) f₁ C₁)
    (ν ⁻¹' (plateau∩U₁))

/-- Construct a genuine single original symplectic correction
near a compact physical seam. Neither the two branch supports
nor their physical windows are assumed disjoint. A second
actual compact cutoff keeps the map unchanged off its support. -/
theorem exists_actualNativeJoinedPhysicalPotential
    (ψ:SmoothAction D G E M) (η:SymplecticForm E M) (ν:M→V)
    (hψ:ψ.IsSymplectic η) (hν:IsMomentMap ψ η ν)
    (hP:Convex ℝ (range ν)) (hi:(interior (range ν)).Nonempty)
    (U₀ U₁ K:Set V) (ho₀:IsOpen U₀) (ho₁:IsOpen U₁) (hK:IsCompact K) (hCov:K⊆U₀∪U₁)
    (q:V) (hq:q∈range ν∩(U₀∩U₁)) (hc:IsPreconnected (range ν∩(U₀∩U₁)))
    (f₀ f₁:V→ℝ) (C₀ C₁:G)
    (hf₀:ContDiffOn ℝ ∞ f₀ (range ν∩U₀)) (hf₁:ContDiffOn ℝ ∞ f₁ (range ν∩U₁))
    (hPhase:EqOn (actualPhysicalPotentialPhase (range ν∩U₀) f₀ C₀)
      (actualPhysicalPotentialPhase (range ν∩U₁) f₁ C₁) (range ν∩(U₀∩U₁))) :
    Nonempty (ActualNativeJoinedPhysicalPotential ψ η ν U₀ U₁ K f₀ f₁ C₀ C₁ q) := by
  let P := range ν
  obtain ⟨A⟩ := exists_actualAlignedPhysicalPotentialPair P U₀ U₁ hP hi ho₀ ho₁ hc q hq f₀ f₁ C₀ C₁ hf₀ hf₁ hPhase
  obtain ⟨L⟩ := exists_actualCompatiblePhysicalBlend P U₀ U₁ K hP hi ho₀ ho₁ hK hCov
    A.left A.right A.left_smooth A.right_smooth A.same_scalar
  obtain ⟨χ,O,hχ,hO,hKO,hOL,hCompact,hS,hOne,_⟩ :=
    exists_actualCompactPhysicalBumpCover K L.window hK L.open_window L.covers
  let F := fun v↦χ v*L.scalar v
  have hF : ContDiffOn ℝ ∞ F P :=
    actualRelativePhysicalBump_contDiffOn P (P∩L.window) L.window L.open_window Subset.rfl
      χ L.scalar hχ hS L.smooth
  obtain ⟨B,hB⟩ := exists_actualNativePhysicalSymplecticGauge ψ η ν hψ hν P hP hi F hF 1 univ
    isOpen_univ (fun _ _ _↦mem_univ _) (fun x _↦mem_range_self x)
  have hS₀ := hB.source_eq
  have hT₀ := hB.target_eq
  have hChecked : Chapter28ActualNativeSaturatedComparisonAlgebra.ActualNativeSaturatedComparison
      ψ.action ψ.action ν ν η.form η.form univ B := by
    refine ⟨isOpen_univ,by rw [hS₀,preimage_univ],by rw [hT₀,preimage_univ],?_,?_,?_,?_⟩
    · intro g y _
      exact ⟨hS₀.symm ▸ mem_univ _,(hB.equivariant g y (mem_univ _)).2⟩
    · intro g y _
      exact hT₀.symm ▸ mem_univ _
    · exact fun y _↦hB.moment y (mem_univ _)
    · exact fun y _↦hB.symplectic y (mem_univ _)
  have hu := uniqueDiffOn_convex hP hi
  have hStationary (y:M) (hy:ν y∉tsupport χ) : B y=y := by
    have hd := (actualRelativePhysicalBump_hasFDerivAt_off_support χ L.scalar (ν y) hy).hasFDerivWithinAt (s:=P)
    have ha : actualPhysicalGaugeAngle P F (ν y)=(0:N→ℝ) := by
      change (actualOriginalPhysicalAngleEquiv (N:=N)).symm (fderivWithin ℝ F P (ν y))=0
      rw [hd.fderivWithin (hu _ (mem_range_self y)),_root_.map_zero]
    rw [congrFun hB.forward y]
    change ψ.action (1*actualStockPeriodExp (actualPhysicalGaugeAngle P F (ν y))) y=y
    rw [ha,actualStockPeriodExp_zero,mul_one,ψ.one]
  let J : ActualNativeTargetSupportedGauge ψ.action ν η.form :=
    ⟨B,tsupport χ,hChecked,hCompact,hStationary⟩
  have hPlateau (v:V) (hv:v∈P) (ho:v∈O) :
      fderivWithin ℝ F P v=fderivWithin ℝ L.scalar (P∩L.window) v := by
    have hD := (L.smooth.differentiableOn (by simp) v ⟨hv,hOL ho⟩).hasFDerivWithinAt
    have h := actualRelativePhysicalBump_hasFDerivWithinAt_plateau P (P∩L.window) O hO
      (fun _ w↦⟨w.1,hOL w.2⟩) χ L.scalar hOne v hv ho _ hD
    exact h.fderivWithin (hu v hv)
  refine ⟨⟨A,L,χ,O,hχ,hO,hKO,hOL,hOne,hS,hF,J,rfl,hB.forward,?_,?_⟩⟩
  · intro x hx
    let v := ν x
    have hv : v∈P := mem_range_self x
    have he : actualPhysicalGaugeAngle P F v=actualPhysicalGaugeAngle (P∩U₀) A.left v := by
      change (actualOriginalPhysicalAngleEquiv (N:=N)).symm (fderivWithin ℝ F P v)=
        (actualOriginalPhysicalAngleEquiv (N:=N)).symm (fderivWithin ℝ A.left (P∩U₀) v)
      rw [hPlateau v hv hx.1,L.derivative_left ⟨hv,hOL hx.1,hx.2⟩]
    have ha : (1:G)*actualStockPeriodExp (actualPhysicalGaugeAngle (P∩U₀) A.left v)=
        C₀*actualStockPeriodExp (actualPhysicalGaugeAngle (P∩U₀) f₀ v) := A.left_phase ⟨hv,hx.2⟩
    change B x=actualNativePhysicalGaugeMap ψ ν (P∩U₀) f₀ C₀ x
    rw [congrFun hB.forward x]
    change ψ.action (1*actualStockPeriodExp (actualPhysicalGaugeAngle P F v)) x=
      ψ.action (C₀*actualStockPeriodExp (actualPhysicalGaugeAngle (P∩U₀) f₀ v)) x
    rw [he,ha]
  · intro x hx
    let v := ν x
    have hv : v∈P := mem_range_self x
    have he : actualPhysicalGaugeAngle P F v=actualPhysicalGaugeAngle (P∩U₁) A.right v := by
      change (actualOriginalPhysicalAngleEquiv (N:=N)).symm (fderivWithin ℝ F P v)=
        (actualOriginalPhysicalAngleEquiv (N:=N)).symm (fderivWithin ℝ A.right (P∩U₁) v)
      rw [hPlateau v hv hx.1,L.derivative_right ⟨hv,hOL hx.1,hx.2⟩]
    have ha : (1:G)*actualStockPeriodExp (actualPhysicalGaugeAngle (P∩U₁) A.right v)=
        C₁*actualStockPeriodExp (actualPhysicalGaugeAngle (P∩U₁) f₁ v) := A.right_phase ⟨hv,hx.2⟩
    change B x=actualNativePhysicalGaugeMap ψ ν (P∩U₁) f₁ C₁ x
    rw [congrFun hB.forward x]
    change ψ.action (1*actualStockPeriodExp (actualPhysicalGaugeAngle P F v)) x=
      ψ.action (C₁*actualStockPeriodExp (actualPhysicalGaugeAngle (P∩U₁) f₁ v)) x
    rw [he,ha]

#print axioms exists_actualNativeJoinedPhysicalPotential
end CannasHarness.Chapter28ActualNativeJoinedPhysicalPotential
