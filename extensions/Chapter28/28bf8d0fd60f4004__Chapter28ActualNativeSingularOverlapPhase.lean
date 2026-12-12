import CannasHarness.Chapter28ActualCircleSingularRadialFactor
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualNativeSingularOverlapPhase
open CannasHarness.Chapter28ActualClosedStripHadamard
open CannasHarness.Chapter28ActualEvenSquaredRadius
open CannasHarness.Chapter28ActualCircleSingularRadialFactor

variable {P:Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem actualRadiusSquared_mapsTo (C:Set P) (r:ℝ) :
    MapsTo (fun x:P × Complex↦(x.1,‖x.2‖^2)) (complexRadiusBox C r) (squaredRadiusBox C r) := by
  intro x hx
  have h : ‖x.2‖≤r := mem_closedBall_zero_iff.mp hx.2
  refine ⟨hx.1,sq_nonneg _,?_⟩
  change ‖x.2‖^2≤r^2
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- A true open overlap containing a collapsed orbit-coordinate
has a smaller common parameter and complex box. On the literal
squared-radius image of that box the phase is jointly smooth up
to the collapsed face, not only at positive radii. Its value at
the center is the actual original derivative in the real unit
direction of the rotating coordinate. -/
theorem exists_actualCircleRadialPhase_onOpenOverlap (U:Set (P × Complex)) (hU:IsOpen U)
    (f:P × Complex→Complex) (hf:ContDiffOn ℝ ∞ f U) (heq:ActualCircleRotationEquivariantOn f U)
    (hNorm:∀x∈U,‖f x‖=‖x.2‖)
    (p:P) (hp:(p,0)∈U) :
    ∃r>0,let C := closedBall p r
      complexRadiusBox C r⊆U ∧
      ∃a:P×ℝ→Complex,ContDiffOn ℝ ∞ a (squaredRadiusBox C r) ∧
        (∀x∈squaredRadiusBox C r,‖a x‖=1) ∧
        (∀x∈complexRadiusBox C r,(x.1,‖x.2‖^2)∈squaredRadiusBox C r ∧ f x=x.2*a (x.1,‖x.2‖^2)) ∧
        a (p,0)=fderiv ℝ f (p,0) (0,1) := by
  obtain ⟨d,hd,hB⟩ := Metric.isOpen_iff.mp hU (p,0) hp
  let r := d/2
  let C := closedBall p r
  have hr : 0<r := half_pos hd
  have hD : complexRadiusBox C r⊆U := by
    change closedBall p r×ˢclosedBall (0:Complex) r⊆U
    rw [closedBall_prod_same]
    exact (closedBall_subset_ball (half_lt_self hd)).trans hB
  have hpC : p∈interior C := ball_subset_interior_closedBall (mem_ball_self hr)
  have hi : (interior C).Nonempty := ⟨p,hpC⟩
  have hc : Convex ℝ C := convex_closedBall _ _
  have hh : IsClosed C := isClosed_closedBall
  have hfC : ContDiffOn ℝ ∞ f (complexRadiusBox C r) := hf.mono hD
  have heC : ActualCircleRotationEquivariantOn f (complexRadiusBox C r) :=
    fun a x hx↦heq a x (hD hx)
  let a := actualCircleRadialFactor C r f
  refine ⟨r,hr,hD,a,actualCircleRadialFactor_smooth C r hr hh hc hi f hfC heC,
    actualCircleRadialFactor_unit C r hr hh hc hi f hfC heC (fun x hx↦hNorm x (hD hx)),?_,?_⟩
  · intro x hx
    exact ⟨actualRadiusSquared_mapsTo C r hx,actualCircleRadialFactor_factor C r hr hc hi f hfC heC x hx⟩
  · change actualCircleRadialFactor C r f (p,0)=_
    rw [actualCircleRadialFactor_center]
    let j : (P×ℝ)→L[ℝ](P × Complex) := (ContinuousLinearMap.id ℝ P).prodMap Complex.ofRealCLM
    have h0 : j (p,(0:ℝ))=(p,(0:Complex)) := by
      apply Prod.ext rfl
      change (Complex.ofRealCLM (0:ℝ))=0
      exact Complex.ofRealCLM.map_zero
    have hj : (p,(0:ℝ))∈interior (signedRadiusBox C r) := by
      rw [signedRadiusBox,interior_prod_eq,interior_Icc]
      exact ⟨hpC,neg_lt_zero.mpr hr,hr⟩
    have hn : signedRadiusBox C r∈𝓝 (p,(0:ℝ)) := mem_interior_iff_mem_nhds.mp hj
    have hF : HasFDerivAt f (fderiv ℝ f (p,0)) (p,0) :=
      (((hf (p,0) hp).differentiableWithinAt (by simp)).differentiableAt (hU.mem_nhds hp)).hasFDerivAt
    have hK : HasFDerivAt (actualCircleSignedSlice f)
        ((fderiv ℝ f (p,0)).comp j) (p,0) := by
      have hd : HasFDerivAt f (fderiv ℝ f (p,0)) (j (p,(0:ℝ))) := h0.symm ▸ hF
      exact hd.comp (p,0) j.hasFDerivAt
    rw [meridianJet,fderivWithin_of_mem_nhds hn,hK.fderiv]
    rfl

variable {Q:Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Apply the phase statement to the SECOND coordinate of an
actual native transition, with the same marked physical rotation
and preserved complex radius. Openness and smoothness are those
of the actual partial diffeomorphism. This treats one circle
coordinate with all remaining coordinates as natural parameters. -/
theorem exists_actualNativeSingularOverlapPhase
    (τ:PartialDiffeomorph 𝓘(ℝ,P × Complex) 𝓘(ℝ,Q × Complex) (P × Complex) (Q × Complex) ∞)
    (hRot:∀(g:Circle)(x:P × Complex),x∈τ.source→
      (x.1,(g:Complex)*x.2)∈τ.source ∧ (τ (x.1,(g:Complex)*x.2)).2=(g:Complex)*(τ x).2)
    (hRad:∀x∈τ.source,‖(τ x).2‖=‖x.2‖) (p:P) (hp:(p,0)∈τ.source) :
    ∃r>0,let C := closedBall p r
      complexRadiusBox C r⊆τ.source ∧
      ∃a:P×ℝ→Complex,ContDiffOn ℝ ∞ a (squaredRadiusBox C r) ∧
        (∀x∈squaredRadiusBox C r,‖a x‖=1) ∧
        (∀x∈complexRadiusBox C r,(x.1,‖x.2‖^2)∈squaredRadiusBox C r ∧
          (τ x).2=x.2*a (x.1,‖x.2‖^2)) ∧
        a (p,0)=fderiv ℝ (fun x:P × Complex↦(τ x).2) (p,0) (0,1) := by
  let f : P × Complex→Complex := fun x↦(τ x).2
  have hτ : ContDiffOn ℝ ∞ (τ:P × Complex→Q × Complex) τ.source := τ.contMDiffOn_toFun.contDiffOn
  have hf : ContDiffOn ℝ ∞ f τ.source :=
    (ContinuousLinearMap.snd ℝ Q Complex).contDiff.comp_contDiffOn hτ
  exact exists_actualCircleRadialPhase_onOpenOverlap τ.source τ.open_source f hf
    (fun a x hx↦(hRot a x hx).2) hRad p hp

#print axioms exists_actualCircleRadialPhase_onOpenOverlap
#print axioms exists_actualNativeSingularOverlapPhase
end CannasHarness.Chapter28ActualNativeSingularOverlapPhase
