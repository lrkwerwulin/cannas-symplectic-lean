import CannasHarness.Chapter19ActualHW14SphereMinimizing

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
noncomputable section
open Set
open scoped ContDiff Manifold InnerProductSpace Interval
open CannasHarness.Smooth.Ch19HW14
namespace CannasHarness.Audit.HW14_8

variable {n : ℕ}
local notation "A" => EuclideanSpace ℝ (Fin (n+1))
local notation "S" => Metric.sphere (0 : A) 1
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "G" => unitSphereInducedMetric (E := A) (n := n)
local instance sphereDimension (d : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d+1))) = d+1) :=
  ⟨finrank_euclideanSpace_fin⟩

theorem literalRoundSphereShorterArc (p q : S) (hna : (p : A) ≠ -(q : A)) :
    ∃ γ : ℝ → S, ContMDiff IR (𝓡 n) ∞ γ ∧ γ 0 = p ∧ γ 1 = q ∧
      bookArcLength G γ 0 1 = Real.arccos ⟪(p : A),(q : A)⟫_ℝ ∧
      bookRiemannianDistance G 0 1 p q = Real.arccos ⟪(p : A),(q : A)⟫_ℝ ∧
      (∀ t : ℝ, (γ t : A) =
        Real.cos (t*Real.arccos ⟪(p : A),(q : A)⟫_ℝ) • (p : A) +
          Real.sin (t*Real.arccos ⟪(p : A),(q : A)⟫_ℝ) •
          ((Real.sin (Real.arccos ⟪(p : A),(q : A)⟫_ℝ))⁻¹ • ((q : A) - ⟪(p : A),(q : A)⟫_ℝ • (p : A)))) ∧
      (∀ t : ℝ, (γ t : A) ∈ Submodule.span ℝ ({(p : A),(q : A)} : Set A)) ∧
      (p ≠ q → Module.finrank ℝ (Submodule.span ℝ ({(p : A),(q : A)} : Set A)) = 2) ∧
      (∀ δ : ℝ → S, δ 0 = p → δ 1 = q →
        BookPiecewiseSmoothPath (E := EuclideanSpace ℝ (Fin n)) δ 0 1 →
        Real.arccos ⟪(p : A),(q : A)⟫_ℝ ≤ bookArcLength G δ 0 1) := by
  refine ⟨actualSphereShortArc p q hna,actualSphereShortArc_smooth (n := n) p q hna,
    actualSphereShortArc_zero p q hna,actualSphereShortArc_one p q hna,
    actualSphereShortArc_bookArcLength (n := n) p q hna,unitSphere_bookRiemannianDistance_eq_angle (n := n) p q hna,
    (fun _ => rfl), (fun t => sphereAmbientShortArc_mem_plane (p : A) (q : A) t),?_,?_⟩
  · intro h
    exact sphereEndpointPlane_dimension (sphereInclusion_norm p) (sphereInclusion_norm q)
      (fun he => h (Subtype.ext he)) hna
  · intro δ h0 h1 hδ
    change sphereAngle (p : A) (q : A) ≤ _
    simpa only [h0,h1] using unitSphere_angle_le_piecewise_bookArcLength (n := n) zero_lt_one hδ

theorem literalRoundSphereNormalizedUniqueness (p q : S) (hna : (p : A) ≠ -(q : A))
    (δ : ℝ → S) (h0 : δ 0 = p) (h1 : δ 1 = q) (hδ : ContMDiffOn IR (𝓡 n) ∞ δ (Icc 0 1))
    (hC : ∃ k, ∀ t ∈ Icc (0:ℝ) 1, bookSpeed G δ 0 1 t = k)
    (hL : bookArcLength G δ 0 1 = bookRiemannianDistance G 0 1 p q) :
    ∀ t ∈ Icc (0:ℝ) 1, δ t = actualSphereShortArc p q hna t :=
  unitSphere_constant_speed_minimizer_eq_shorter_arc (n := n) hna ⟨h0,h1,hδ⟩ hC hL

theorem literalRoundSphereInducedMetric (p : S) (v w : TangentSpace (𝓡 n) p) :
    ((G).metric p).bilinear v w =
      @inner ℝ A inferInstance
        (mfderiv (𝓡 n) 𝓘(ℝ,A) (Subtype.val : S → A) p v)
        (mfderiv (𝓡 n) 𝓘(ℝ,A) (Subtype.val : S → A) p w) :=
  unitSphereInducedMetric_apply (n := n) p v w

#print axioms literalRoundSphereShorterArc
#print axioms literalRoundSphereNormalizedUniqueness
#print axioms literalRoundSphereInducedMetric
end CannasHarness.Audit.HW14_8
