import CannasHarness.Chapter17ActualKodairaThurstonClosedFormCoverLift
import CannasHarness.Chapter11ActualPunctureRadialPotentialExists
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! Every actual smooth closed one-form on the original quotient has a
genuine radial-mesh primitive upstairs. The deck differences define an
actual additive character, not an assumed abstract period functional. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold unitInterval
open CannasHarness.Smooth.Ch11ActualRadialMesh

namespace CannasHarness.Ch17ActualKodairaThurston

def ktClosedCoverRadialPrimitive (α : KTNativeOneForm) : Phase → ℝ :=
  actualLimitRadialPotential (ktActualOneFormCoverLift α) 0

/-- The true primitive uses the independently accepted finite-mesh limit
on the full real Phase. No integral or supplied primitive is assumed. -/
theorem ktActualOneFormCoverLift_primitive (α : KTNativeOneForm)
    (hs : KTAtlasOneFormSmooth α) (hc : KTAtlasOneFormClosed α) :
    ContDiff ℝ ∞ (ktClosedCoverRadialPrimitive α) ∧
      ∀ z, HasFDerivAt (ktClosedCoverRadialPrimitive α) (ktActualOneFormCoverLift α z) z := by
  have h : StarConvex ℝ (0 : Phase) (univ : Set Phase) := starConvex_univ (0 : Phase)
  have hB := ktActualOneFormCoverLift_smooth α hs
  have hC : ∀ y ∈ (univ : Set Phase), ∀ u v,
      fderiv ℝ (ktActualOneFormCoverLift α) y u v =
        fderiv ℝ (ktActualOneFormCoverLift α) y v u :=
    fun y _ u v => ktActualOneFormCoverLift_closed α hs hc y u v
  obtain ⟨hF,hD⟩ :=
    actual_limit_radial_potential_is_smooth_and_primitive isOpen_univ h hB.contDiffOn hC
  exact ⟨contDiffOn_univ.mp hF,fun y => hD y (mem_univ y)⟩

/-- The change of any true upstairs primitive under a fixed actual deck
transformation is constant on real four-space by a real mean-value argument. -/
theorem ktActualPrimitive_deckDifference_constant (α : KTNativeOneForm) (F : Phase → ℝ)
    (hF : ∀ z, HasFDerivAt F (ktActualOneFormCoverLift α z) z)
    (γ : PrintedGamma) (z : Phase) :
    F (γ • z) - F z = F (γ • (0 : Phase)) - F 0 := by
  let D : Phase → ℝ := fun t => F (γ • t) - F t
  have hn : (∞ : ℕ∞ω) ≠ 0 := by decide
  have hD (t : Phase) : HasFDerivAt D (0 : Phase →L[ℝ] ℝ) t := by
    have hγ : DifferentiableAt ℝ (fun r => γ • r : Phase → Phase) t :=
      (original_gamma_transformation_smooth γ).differentiable hn t
    have hd := ((hF (γ • t)).comp t hγ.hasFDerivAt).sub (hF t)
    rw [ktActualOneFormCoverLift_deck α γ t,sub_self] at hd
    exact hd
  exact is_const_of_fderiv_eq_zero (fun t => (hD t).differentiableAt)
    (fun t => (hD t).fderiv) z 0

def ktActualOneFormDeckCharacter (α : KTNativeOneForm)
    (hs : KTAtlasOneFormSmooth α) (hc : KTAtlasOneFormClosed α) :
    PrintedGamma →* Multiplicative ℝ where
  toFun γ := Multiplicative.ofAdd
    (ktClosedCoverRadialPrimitive α (γ • (0 : Phase)) - ktClosedCoverRadialPrimitive α 0)
  map_one' := by
    change ktClosedCoverRadialPrimitive α ((1 : PrintedGamma) • (0 : Phase)) -
      ktClosedCoverRadialPrimitive α 0 = (0 : ℝ)
    rw [one_smul,sub_self]
  map_mul' γ η := by
    let f := ktClosedCoverRadialPrimitive α
    have he := ktActualPrimitive_deckDifference_constant α f
      (ktActualOneFormCoverLift_primitive α hs hc).2 γ (η • (0 : Phase))
    change f ((γ * η) • (0 : Phase)) - f 0 = (f (γ • (0 : Phase)) - f 0) + (f (η • (0 : Phase)) - f 0)
    rw [mul_smul]
    linarith

theorem ktActualOneFormDeckCharacter_value_at (α : KTNativeOneForm)
    (hs : KTAtlasOneFormSmooth α) (hc : KTAtlasOneFormClosed α) (γ : PrintedGamma) (x : Phase) :
    (ktActualOneFormDeckCharacter α hs hc γ).toAdd =
      ktClosedCoverRadialPrimitive α (γ • x) - ktClosedCoverRadialPrimitive α x :=
  (ktActualPrimitive_deckDifference_constant α (ktClosedCoverRadialPrimitive α)
    (ktActualOneFormCoverLift_primitive α hs hc).2 γ x).symm

/-- The deck periods descend to the genuine based-loop group at the
chosen point, rather than an abstract surrogate for that group. -/
def ktActualOneFormLoopCharacter (α : KTNativeOneForm)
    (hs : KTAtlasOneFormSmooth α) (hc : KTAtlasOneFormClosed α)
    {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q) :
    KTActualBasedLoopGroup q →* Multiplicative ℝ :=
  (ktActualOneFormDeckCharacter α hs hc).comp (ktActualFundamentalLoopGroupEquiv x hx).toMonoidHom

theorem ktActualOneFormLoopCharacter_on_native_lift (α : KTNativeOneForm)
    (hs : KTAtlasOneFormSmooth α) (hc : KTAtlasOneFormClosed α)
    {q : ActualKTQuotient} (x : Phase) (hx : ktProjection x = q) (p : Path q q) :
    (ktActualOneFormLoopCharacter α hs hc x hx (ktActualLoopClass p)).toAdd =
      ktClosedCoverRadialPrimitive α (ktBasedLift x hx p 1) -
        ktClosedCoverRadialPrimitive α (ktBasedLift x hx p 0) := by
  let γ := ktBasedLoopLabel x hx p
  change (ktActualOneFormDeckCharacter α hs hc γ).toAdd = _
  rw [ktActualOneFormDeckCharacter_value_at α hs hc γ x,ktBasedLift_zero,
    show γ • x = ktBasedLift x hx p 1 from ktBasedLoopLabel_smul x hx p]

theorem ktActualOneFormLoopCharacter_anchor_independent (α : KTNativeOneForm)
    (hs : KTAtlasOneFormSmooth α) (hc : KTAtlasOneFormClosed α)
    {q : ActualKTQuotient} (x y : Phase) (hx : ktProjection x = q) (hy : ktProjection y = q) :
    ktActualOneFormLoopCharacter α hs hc y hy = ktActualOneFormLoopCharacter α hs hc x hx := by
  apply MonoidHom.ext
  intro a
  obtain ⟨δ,rfl⟩ := (ktProjection_eq_iff_exists_smul x y).1 (hx.trans hy.symm)
  let χ := ktActualOneFormDeckCharacter α hs hc
  change χ (ktActualFundamentalLoopGroupEquiv (δ • x) hy a) = χ (ktActualFundamentalLoopGroupEquiv x hx a)
  rw [ktActualFundamentalLoopGroupEquiv_changeAnchor x hx δ hy,map_mul,map_mul,map_inv,
    mul_comm (χ δ),mul_assoc,mul_inv_cancel,mul_one]

#print axioms ktActualOneFormCoverLift_primitive
#print axioms ktActualPrimitive_deckDifference_constant
#print axioms ktActualOneFormDeckCharacter
#print axioms ktActualOneFormLoopCharacter_on_native_lift
#print axioms ktActualOneFormLoopCharacter_anchor_independent

end CannasHarness.Ch17ActualKodairaThurston
