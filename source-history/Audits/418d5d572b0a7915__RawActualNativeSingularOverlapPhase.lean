import CannasHarness.Chapter28ActualNativeSingularOverlapPhase

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
noncomputable section
open Set Metric Topology
open scoped ContDiff Manifold
namespace RawActualNativeSingularOverlapPhase
open CannasHarness.Chapter28ActualClosedStripHadamard
open CannasHarness.Chapter28ActualEvenSquaredRadius
open CannasHarness.Chapter28ActualCircleSingularRadialFactor
open CannasHarness.Chapter28ActualNativeSingularOverlapPhase

theorem realMixedPolynomial_evenToSquare_atZero_andPositive :
    let g : ℝ×ℝ→ℝ := fun x↦x.1*x.2^2
    ContDiffOn ℝ ∞ (actualEvenSquareRead g) (squaredRadiusBox univ 1) ∧
      ∀(p s:ℝ),s∈Icc 0 1→actualEvenSquareRead g (p,s)=p*s := by
  dsimp only
  let g : ℝ×ℝ→ℝ := fun x↦x.1*x.2^2
  have hg : ContDiff ℝ ∞ g := by
    dsimp [g]
    fun_prop
  have he : ∀x∈signedRadiusBox (univ:Set ℝ) 1,g (x.1,-x.2)=g x := by
    intro x _
    change x.1*(-x.2)^2=x.1*x.2^2
    ring
  refine ⟨actualEvenSquareRead_smooth univ 1 zero_lt_one isClosed_univ (convex_univ)
    (by simp) g hg.contDiffOn he,?_⟩
  intro p s hs
  change p*(Real.sqrt s)^2=p*s
  rw [Real.sq_sqrt hs.1]

local notation "P" => (ℝ × Complex)
local notation "X" => (P × Complex)

theorem actualNativeOverlap_oneCollapsedSlot_withRealAndComplexParameters
    (τ:PartialDiffeomorph 𝓘(ℝ,X) 𝓘(ℝ,X) X X ∞)
    (hRot:∀(a:Circle)(x:X),x∈τ.source→
      (x.1,(a:Complex)*x.2)∈τ.source ∧ (τ (x.1,(a:Complex)*x.2)).2=(a:Complex)*(τ x).2)
    (hRad:∀x∈τ.source,‖(τ x).2‖=‖x.2‖) (p:P) (hp:(p,0)∈τ.source) :
    ∃r>0,let C := closedBall p r
      complexRadiusBox C r⊆τ.source ∧
      ∃a:P×ℝ→Complex,ContDiffOn ℝ ∞ a (squaredRadiusBox C r) ∧
        (∀x∈squaredRadiusBox C r,‖a x‖=1) ∧
        (∀x∈complexRadiusBox C r,(τ x).2=x.2*a (x.1,‖x.2‖^2)) ∧
        a (p,0)=fderiv ℝ (fun x:X↦(τ x).2) (p,0) (0,1) := by
  obtain ⟨r,hr,hU,a,ha,hu,hEq,hd⟩:=exists_actualNativeSingularOverlapPhase τ hRot hRad p hp
  exact ⟨r,hr,hU,a,ha,hu,fun x hx↦(hEq x hx).2,hd⟩

#print axioms realMixedPolynomial_evenToSquare_atZero_andPositive
#print axioms actualNativeOverlap_oneCollapsedSlot_withRealAndComplexParameters
end RawActualNativeSingularOverlapPhase
