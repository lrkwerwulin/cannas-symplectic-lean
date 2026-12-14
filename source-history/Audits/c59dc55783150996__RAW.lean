import CannasHarness.HW23ActualBoundaryOrientationTransition
import CannasHarness.HW23ActualExcisionClockwiseFlattenedOrientation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Topology Metric Function
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualBoundaryOrientationRAW
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointExcision
open CannasHarness.Smooth.HW23ActualHalfspaceOverlap
open CannasHarness.Smooth.HW23ActualBoundaryOrientationTransition
open CannasHarness.Smooth.HW23ActualExcisionClockwiseFlattenedOrientation
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualBoundaryTaggedLimit

local notation "P" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)

theorem raw_actualOrientedBoundaryChange {A : Set M} (a₀ : A)
    (H K : OpenPartialHomeomorph M P)
    (hH : ∀ x ∈ H.source, x ∈ A ↔ 0 ≤ (H x).1)
    (hK : ∀ x ∈ K.source, x ∈ A ↔ 0 ≤ (K x).1)
    (hHs : ContMDiffOn IE IP ∞ H H.source)
    (hHi : ContMDiffOn IP IE ∞ H.symm H.target)
    (hKs : ContMDiffOn IE IP ∞ K K.source)
    (hKi : ContMDiffOn IP IE ∞ K.symm K.target)
    (s : ℝ) (h₁ : (0,s) ∈ H.target) (h₂ : H.symm (0,s) ∈ K.source) :
    let D := fderiv ℝ (fun w : P => K (H.symm w)) (0,s)
    let R := (restrictAmbientHalfspace a₀ H hH).symm.trans (restrictAmbientHalfspace a₀ K hK)
    0 < Matrix.det !![(D (1,0)).1,(D (0,1)).1;(D (1,0)).2,(D (0,1)).2] →
      0 < (D (1,0)).1 ∧ (D (0,1)).1 = 0 ∧
      HasDerivAt (fun t : ℝ => (R ⟨(0,t),le_rfl⟩ : P).2) (D (0,1)).2 s ∧
      (D (0,-1)).2 < 0 := by
  have hz : (0,s) ∈ (ambientHalfspaceTransition H K).source := by
    rw [ambientHalfspaceTransition_source]
    exact ⟨h₁,h₂⟩
  obtain ⟨hOne,hZero,hDeriv,_,hDir⟩ :=
    actualRestrictedHalfspaceBoundary_orientation a₀ H K hH hK hHs hHi hKs hKi
      (0,s) hz rfl
  dsimp only
  intro hPos
  have hDown := hDir.mp hPos
  have hNeg : -((0,1) : P) = ((0,-1) : P) := by
    apply Prod.ext <;> simp
  rw [hNeg] at hDown
  exact ⟨hOne,hZero,hDeriv,hDown⟩

variable [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M] [AddAction RadianCircle M]

theorem raw_actualExcisionClockwiseOutwardFirst
    (hF : ({p : M | ∀ a : RadianCircle, a +ᵥ p = p} : Set M).Finite)
    (e : E ≃ₗᵢ[ℝ] ℂ) :
    let F := ({p : M | ∀ a : RadianCircle, a +ᵥ p = p} : Set M)
    let c := fun p : M => extChartAt IE p
    let A := fun r : ℝ => (⋃ p ∈ F, (c p).symm '' ball (c p p) r)ᶜ
    ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → r < R → ∀ p ∈ F, ∀ t : ℝ,
      let γ := fun s : ℝ => (c p).symm
        (c p p + r • e.symm (Complex.exp (Complex.I * ((-s : ℝ) : ℂ))))
      ∃ H : OpenPartialHomeomorph M P, γ t ∈ H.source ∧ H (γ t) = (0,0) ∧
        (∀ x ∈ H.source, x ∈ A r ↔ 0 ≤ (H x).1) ∧
        (show E →L[ℝ] P from mfderiv IE IP H (γ t))
          ((show ℝ →L[ℝ] E from mfderiv IR IE γ t) 1) = (0,-r) := by
  letI : ProperSpace E := e.symm.antilipschitz.properSpace e.symm.continuous e.symm.surjective
  obtain ⟨R,hR,hE⟩ := actualExcision_clockwiseNativeFlattenedOrientation (E := E) hF e
  refine ⟨R,hR,?_⟩
  intro r hr hrs p hp t
  obtain ⟨H,hq,h0,_,_,hSign,_,hCW,_,_⟩ := hE r hr hrs p hp t
  exact ⟨H,hq,h0,hSign,hCW⟩

#print axioms raw_actualOrientedBoundaryChange
#print axioms raw_actualExcisionClockwiseOutwardFirst
end CannasHarness.Smooth.HW23ActualBoundaryOrientationRAW
