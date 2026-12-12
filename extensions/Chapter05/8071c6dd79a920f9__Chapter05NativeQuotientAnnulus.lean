import CannasHarness.Chapter05ActualAnnulusPhase
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch05NativeQuotientAnnulus
open Ch05InwardChordHomeomorph Ch05ActualAnnulusPhase Ch05PhaseProductHomeomorph
open Ch05CanonicalInwardNormal Ch05ActualInwardHalfPlane Ch05ContinuousSpecularReturn

/-- Native R/Z times the actual OPEN tangential interval. This is not a
new transported topology. Its angular coordinate is normalized convex
gauge angle, NOT asserted to equal the original arc-length parameter. -/
abbrev QuotientAnnulus:Type := AddCircle (1:ℝ) × TangentialInterval

def unitCircleHomeomorph:Metric.sphere (0:ℂ) 1≃ₜCircle := Homeomorph.refl _

def sphereQuotientHomeomorph:Metric.sphere (0:ℂ) 1≃ₜAddCircle (1:ℝ) :=
  unitCircleHomeomorph.trans (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).symm

def quotientAnnulusHomeomorph (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1):InwardPhase K≃ₜQuotientAnnulus :=
  (actualAnnulusHomeomorph K hK hs χ hχ hb hu hp).trans
    (sphereQuotientHomeomorph.prodCongr (Homeomorph.refl TangentialInterval))

def quotientAnnulusReturnHomeomorph (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1):QuotientAnnulus≃ₜQuotientAnnulus :=
  ((quotientAnnulusHomeomorph K hK hs χ hχ hb hu hp).symm.trans
    (billiardReturnHomeomorph K hK hs χ hχ hb hu hp)).trans
    (quotientAnnulusHomeomorph K hK hs χ hχ hb hu hp)

theorem quotientAnnulus_return_conjugacy (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (s:InwardPhase K):
    quotientAnnulusHomeomorph K hK hs χ hχ hb hu hp (billiardReturnHomeomorph K hK hs χ hχ hb hu hp s)=
      quotientAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp (quotientAnnulusHomeomorph K hK hs χ hχ hb hu hp s) := by
  change _=quotientAnnulusHomeomorph K hK hs χ hχ hb hu hp
    (billiardReturnHomeomorph K hK hs χ hχ hb hu hp
      ((quotientAnnulusHomeomorph K hK hs χ hχ hb hu hp).symm (quotientAnnulusHomeomorph K hK hs χ hχ hb hu hp s)))
  rw [Homeomorph.symm_apply_apply]

theorem quotientAnnulus_forward_tangential (K:Set ℂ) (hK:IsCompact K) (hs:StrictConvex ℝ K)
    (χ:ℝ→ℂ) (hχ:ContDiff ℝ ∞ χ) (hb:range χ=frontier K) (hu:∀a,‖deriv χ a‖=1)
    (hp:Function.Periodic χ 1) (s:InwardPhase K):
    (quotientAnnulusHomeomorph K hK hs χ hχ hb hu hp s).2.1=
      tangentCoord (inwardNormal K χ hb (interiorPoint K hK.isClosed hs χ hb hu) ⟨s.1.1,s.2.1⟩) s.1.2:=rfl

#print axioms unitCircleHomeomorph
#print axioms sphereQuotientHomeomorph
#print axioms quotientAnnulusHomeomorph
#print axioms quotientAnnulusReturnHomeomorph
#print axioms quotientAnnulus_return_conjugacy
#print axioms quotientAnnulus_forward_tangential
end CannasHarness.Smooth.Ch05NativeQuotientAnnulus
