import CannasHarness.Chapter05OppositeTwistLiftCrossing
import CannasHarness.Chapter05CanonicalClosedAnnulusIntersection

/-! A completely constructed integrable subclass of the original opposite-twist
closed-annulus theorem. This is not the general Poincare-Birkhoff theorem. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology MeasureTheory
namespace CannasHarness.Ch05NativeIntegrableTwist
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing
  Ch05CanonicalClosedAnnulusIntersection

/-- A genuine annulus homeomorphism, with explicit inverse and no map supplier. -/
def integrableTwist (τ : Radius → ℝ) (hτ : Continuous τ) : ClosedAnnulus ≃ₜ ClosedAnnulus where
  toFun p := (p.1 + (τ p.2 : AddCircle (1 : ℝ)), p.2)
  invFun p := (p.1 - (τ p.2 : AddCircle (1 : ℝ)), p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := (continuous_fst.add ((AddCircle.continuous_mk' (1 : ℝ)).comp
    (hτ.comp continuous_snd))).prodMk continuous_snd
  continuous_invFun := (continuous_fst.sub ((AddCircle.continuous_mk' (1 : ℝ)).comp
    (hτ.comp continuous_snd))).prodMk continuous_snd

/-- The native real-strip lift is constructed and exactly projects to the map. -/
def integrableLift (τ : Radius → ℝ) (hτ : Continuous τ) :
    ActualLift (integrableTwist τ hτ) where
  toFun p := (p.1 + τ p.2, p.2)
  continuous_toFun := (continuous_fst.add (hτ.comp continuous_snd)).prodMk continuous_snd
  projects p := by simp [annulusCover, integrableTwist]
  deck p := by dsimp; congr 1; ring

/-- Product Haar/Lebesgue area preservation is proved for the actual map,
not included as an assumed derivative/Jacobian supplier. -/
theorem integrableTwist_preserves_standard_area (τ : Radius → ℝ) (hτ : Continuous τ) :
    MeasurePreserving (integrableTwist τ hτ) closedAnnulusArea closedAnnulusArea := by
  letI := radialArea_finite
  have hg : Measurable (fun p : Radius × AddCircle (1 : ℝ) =>
      p.2 + (τ p.1 : AddCircle (1 : ℝ))) :=
    (continuous_snd.add ((AddCircle.continuous_mk' (1 : ℝ)).comp
      (hτ.comp continuous_fst))).measurable
  have hs : MeasurePreserving
      (fun p : Radius × AddCircle (1 : ℝ) => (p.1, p.2 + (τ p.1 : AddCircle (1 : ℝ))))
      (radialArea.prod volume) (radialArea.prod volume) :=
    (MeasurePreserving.id radialArea).skew_product hg (ae_of_all _ fun r =>
      (measurePreserving_add_right (volume : Measure (AddCircle (1 : ℝ)))
        (τ r : AddCircle (1 : ℝ))).map_eq)
  have hswap : MeasurePreserving (Prod.swap : ClosedAnnulus → Radius × AddCircle (1 : ℝ))
      closedAnnulusArea (radialArea.prod volume) := Measure.measurePreserving_swap
  have hswap' : MeasurePreserving (Prod.swap : Radius × AddCircle (1 : ℝ) → ClosedAnnulus)
      (radialArea.prod volume) closedAnnulusArea := Measure.measurePreserving_swap
  exact hswap'.comp (hs.comp hswap)

theorem integrableTwist_preserves_boundaries (τ : Radius → ℝ) (hτ : Continuous τ) :
    (∀ p, (((integrableTwist τ hτ) p).2 : ℝ) = -1 ↔ (p.2 : ℝ) = -1) ∧
    (∀ p, (((integrableTwist τ hτ) p).2 : ℝ) = 1 ↔ (p.2 : ℝ) = 1) :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- In the native integrable case, the real zero displacement already fixes
an entire actual interior circle, rather than merely an angular coordinate. -/
theorem integrableTwist_fixed_circle (τ : Radius → ℝ) (hτ : Continuous τ)
    (hbottom : τ bottomRadius < 0) (htop : 0 < τ topRadius) :
    ∃ r : Radius, (r : ℝ) ∈ Ioo (-1) 1 ∧
      ∀ c : AddCircle (1 : ℝ), integrableTwist τ hτ (c, r) = (c, r) := by
  obtain ⟨r, hr, hzero⟩ := exists_zero_angular_displacement (integrableLift τ hτ)
    (fun x => by dsimp [integrableLift]; linarith)
    (fun x => by dsimp [integrableLift]; linarith) 0
  have hz : τ r = 0 := by simpa [integrableLift] using hzero
  refine ⟨r, hr, fun c => ?_⟩
  simp [integrableTwist, hz]

/-- Both literal choices of opposite boundary-twist orientation are covered. -/
theorem integrableTwist_fixed_circle_of_opposite (τ : Radius → ℝ) (hτ : Continuous τ)
    (hopposite : (τ bottomRadius < 0 ∧ 0 < τ topRadius) ∨
      (0 < τ bottomRadius ∧ τ topRadius < 0)) :
    ∃ r : Radius, (r : ℝ) ∈ Ioo (-1) 1 ∧
      ∀ c : AddCircle (1 : ℝ), integrableTwist τ hτ (c, r) = (c, r) := by
  rcases hopposite with h | h
  · exact integrableTwist_fixed_circle τ hτ h.1 h.2
  · obtain ⟨r, hr, hzero⟩ := exists_zero_angular_displacement
      (integrableLift (fun r => -τ r) hτ.neg)
      (fun x => by dsimp [integrableLift]; linarith [h.1])
      (fun x => by dsimp [integrableLift]; linarith [h.2]) 0
    have hz : τ r = 0 := by dsimp [integrableLift] at hzero; linarith
    exact ⟨r, hr, fun c => by simp [integrableTwist, hz]⟩

/-- Constructive distinct witnesses on any actual fixed core circle. -/
theorem two_distinct_points_of_fixed_circle (e : ClosedAnnulus → ClosedAnnulus)
    (r : Radius) (hfixed : ∀ c : AddCircle (1 : ℝ), e (c, r) = (c, r)) :
    ∃ p q : ClosedAnnulus, p ≠ q ∧ e p = p ∧ e q = q := by
  refine ⟨(0, r), (((1 / 2 : ℝ) : AddCircle (1 : ℝ)), r), ?_, hfixed 0, hfixed _⟩
  intro heq
  have hhalf : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := (congrArg Prod.fst heq).symm
  have hz : (1 / 2 : ℝ) = 0 :=
    (AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num : (1 / 2 : ℝ) ∈ Ico 0 1)).mp hhalf
  norm_num at hz

/-- The two distinct fixed points are actual points of the original annulus. -/
theorem integrableTwist_two_distinct_fixed_points (τ : Radius → ℝ) (hτ : Continuous τ)
    (hbottom : τ bottomRadius < 0) (htop : 0 < τ topRadius) :
    ∃ p q : ClosedAnnulus, p ≠ q ∧ integrableTwist τ hτ p = p ∧
      integrableTwist τ hτ q = q := by
  obtain ⟨r, _, hfixed⟩ := integrableTwist_fixed_circle τ hτ hbottom htop
  exact two_distinct_points_of_fixed_circle (integrableTwist τ hτ) r hfixed

/-- Native two-point conclusion for this completely constructed integrable
class, with either opposite boundary-twist orientation. -/
theorem integrableTwist_two_fixed_points_of_opposite (τ : Radius → ℝ) (hτ : Continuous τ)
    (hopposite : (τ bottomRadius < 0 ∧ 0 < τ topRadius) ∨
      (0 < τ bottomRadius ∧ τ topRadius < 0)) :
    ∃ p q : ClosedAnnulus, p ≠ q ∧ integrableTwist τ hτ p = p ∧
      integrableTwist τ hτ q = q := by
  obtain ⟨r, _, hfixed⟩ := integrableTwist_fixed_circle_of_opposite τ hτ hopposite
  exact two_distinct_points_of_fixed_circle (integrableTwist τ hτ) r hfixed

#print axioms integrableTwist_preserves_standard_area
#print axioms integrableTwist_preserves_boundaries
#print axioms integrableTwist_fixed_circle
#print axioms integrableTwist_fixed_circle_of_opposite
#print axioms two_distinct_points_of_fixed_circle
#print axioms integrableTwist_two_distinct_fixed_points
#print axioms integrableTwist_two_fixed_points_of_opposite
end CannasHarness.Ch05NativeIntegrableTwist
