import CannasHarness.Chapter13LocalSymplecticGauge
import Mathlib.Analysis.Normed.Ring.Units

/-! # Genuine smooth local congruence of skew forms
The canonical root correction is smoothly parameterized on its actual
skew/injectivity/invertible-intertwiner locus; that last condition is
open and is satisfied at the reference form. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch13LocalSymplecticGaugeSmooth
open Ch13PolarOperatorRoot Ch13PolarRootAlgebra Ch13FixedPolar Ch13LocalSymplecticGauge
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
local instance : CompleteSpace H := FiniteDimensional.complete ℝ H

theorem adjoint_smooth : ContDiff ℝ ∞ (fun T : Op H => T.adjoint) := by
  let A : Op H →L[ℝ] Op H :=
    (ContinuousLinearMap.adjoint : (Op H) ≃ₗᵢ[ℝ] (Op H)).toContinuousLinearEquiv.toContinuousLinearMap
  exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := Op H) (F := Op H) (n := ∞) A

theorem isOpen_invertible : IsOpen {T : Op H | T.IsInvertible} := by
  have he : {T : Op H | T.IsInvertible} = {T : Op H | IsUnit T} := by
    ext T
    constructor
    · intro h
      exact ContinuousLinearMap.isUnit_iff_bijective.mpr h.bijective
    · intro h
      have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp h
      exact ⟨(LinearEquiv.ofBijective T.toLinearMap hbij).toContinuousLinearEquiv,rfl⟩
  rw [he]
  exact Units.isOpen

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem intertwiner_contDiffOn {s : Set X} {W : X → Op H} (W0 : Op H)
    (hW : ContDiffOn ℝ ∞ W s) (hSk : ∀ x ∈ s, SkewOp (W x))
    (hi : ∀ x ∈ s, Function.Injective (W x)) :
    ContDiffOn ℝ ∞ (fun x => intertwiner W0 (W x)) s :=
  contDiffOn_const.sub ((polarJ_contDiffOn hW hSk hi).clm_comp contDiffOn_const)

theorem pullPositive_contDiffOn {s : Set X} {W : X → Op H} (W0 : Op H)
    (hW : ContDiffOn ℝ ∞ W s) (hSk : ∀ x ∈ s, SkewOp (W x))
    (hi : ∀ x ∈ s, Function.Injective (W x)) :
    ContDiffOn ℝ ∞ (fun x => pullPositive W0 (W x)) s := by
  have hT := intertwiner_contDiffOn W0 hW hSk hi
  have hP : ContDiffOn ℝ ∞ (fun x => positiveFactor (W x)) s :=
    root_contDiffOn (hW.clm_comp hW).neg (fun x hx => normalOp_positive _ (hSk x hx) (hi x hx))
  exact (adjoint_smooth.comp_contDiffOn hT).clm_comp (hP.clm_comp hT)

/-- Actual C-infinity dependence of the root-corrected native congruence. -/
theorem gauge_contDiffOn {s : Set X} {W : X → Op H} (W0 : Op H)
    (hW : ContDiffOn ℝ ∞ W s) (hSk : ∀ x ∈ s, SkewOp (W x))
    (hi : ∀ x ∈ s, Function.Injective (W x))
    (hInv : ∀ x ∈ s, (intertwiner W0 (W x)).IsInvertible) :
    ContDiffOn ℝ ∞ (fun x => gauge W0 (W x)) s := by
  have hT := intertwiner_contDiffOn W0 hW hSk hi
  have hQ := pullPositive_contDiffOn W0 hW hSk hi
  have hK := inverse_root_contDiffOn hQ
    (fun x hx => pullPositive_positive W0 (W x) (hSk x hx) (hi x hx) (hInv x hx))
  exact hT.clm_comp (hK.clm_comp contDiffOn_const)

/-- Along an actual smooth skew/invertible family, the locality condition
holds on a genuine neighborhood of the reference parameter. -/
theorem eventually_intertwiner_invertible {s : Set X} {W : X → Op H} {x0 : X}
    (hs : s ∈ 𝓝 x0) (hW : ContDiffOn ℝ ∞ W s)
    (hSk : ∀ x ∈ s, SkewOp (W x)) (hi : ∀ x ∈ s, Function.Injective (W x)) :
    ∀ᶠ x in 𝓝 x0, (intertwiner (W x0) (W x)).IsInvertible := by
  have hx0 : x0 ∈ s := mem_of_mem_nhds hs
  have hT := (intertwiner_contDiffOn (W x0) hW hSk hi).contDiffAt hs
  have h0 := intertwiner_self_isInvertible (W x0) (hSk x0 hx0) (hi x0 hx0)
  exact hT.continuousAt.eventually (isOpen_invertible.mem_nhds h0)

end CannasHarness.Smooth.Ch13LocalSymplecticGaugeSmooth
