import CannasHarness.Chapter11LinearContactPotential
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! # The actual stereographic odd sphere carries the radial contact form
The actual derivative of the sphere inclusion is used, with its exact range
and injectivity. No tangent-space identification, immersion, contactness, or
pullback exterior-derivative formula is supplied as a hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch11NativeSphereContact
open Ch11LinearContactPotential
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {n : ℕ} [Fact (Module.finrank ℝ H = n + 1)]
local notation "S" => sphere (0 : H) 1
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "IV" => 𝓘(ℝ,V)
local notation "IH" => 𝓘(ℝ,H)

/-- The actual sphere inclusion differential. -/
def push (p : S) : V →L[ℝ] H := mfderiv IV IH (fun q : S => q.val) p

theorem push_injective (p : S) : Function.Injective (push (n := n) p) := mfderiv_coe_sphere_injective (n := n) p

theorem push_perp (p : S) (u : V) : inner ℝ (p : H) (push p u) = 0 := by
  have hr : push p u ∈ (ℝ ∙ (p : H))ᗮ := by
    rw [← range_mfderiv_coe_sphere (n := n) p]
    exact ⟨u,rfl⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hr

theorem mem_push_range (p : S) (v : H) (hv : inner ℝ (p : H) v = 0) :
    ∃ u : V, push p u = v := by
  have hr : v ∈ (ℝ ∙ (p : H))ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv
  rw [← range_mfderiv_coe_sphere (n := n) p] at hr
  exact hr

/-- The actual pullback of the half-scaled radial potential. -/
def contactForm (J : H →L[ℝ] H) : Form V S 1 :=
  Form.pullback (fun q : S => q.val) (potential J)

theorem contactForm_eval (J : H →L[ℝ] H) (p : S) (u : V) :
    Form.eval₁ (contactForm J) p u = (1 / 2 : ℝ) * inner ℝ (J (p : H)) (push p u) := rfl

theorem contactForm_exterior (J : H →L[ℝ] H)
    (hSk : ∀ u v : H, inner ℝ (J u) v = -inner ℝ u (J v)) (p : S) (u v : V) :
    Form.eval₂ (Form.exteriorDerivative (contactForm J)) p u v = inner ℝ (J (push p u)) (push p v) :=
  pullback_potential_exterior J hSk (fun q : S => q.val) contMDiff_coe_sphere p u v

/-- The skew orthogonal complex model produces the actual contact form on
the native real sphere, including its given stereographic smooth structure. -/
theorem contactForm_isContact (J : H →L[ℝ] H)
    (hSk : ∀ u v : H, inner ℝ (J u) v = -inner ℝ u (J v))
    (hSq : ∀ u : H, J (J u) = -u) : Form.IsContactForm (contactForm (n := n) J) := by
  have hi : Function.Injective J := by
    intro u v huv
    have h := congrArg J huv
    rw [hSq,hSq] at h
    exact neg_injective h
  have hO (u v : H) : inner ℝ (J u) (J v) = inner ℝ u v := by
    rw [hSk,hSq,inner_neg_right,neg_neg]
  have hdiag (u : H) : inner ℝ u (J u) = 0 := by
    have h := hSk u u
    have hc : inner ℝ (J u) u = inner ℝ u (J u) := real_inner_comm _ _
    rw [hc] at h
    linarith
  refine ⟨pullback_potential_smooth J (fun q : S => q.val) contMDiff_coe_sphere,?_⟩
  intro p
  constructor
  · obtain ⟨v,hv⟩ := mem_push_range (n := n) p (J (p : H)) (hdiag _)
    intro hz
    have he := congrArg (fun a : V [⋀^Fin 1]→L[ℝ] ℝ => a ![v]) hz
    change Form.eval₁ (contactForm J) p v = 0 at he
    rw [contactForm_eval,hv] at he
    have hp : (p : H) ≠ 0 := ne_zero_of_mem_unit_sphere p
    have hjp : J (p : H) ≠ 0 := fun h => hp (hi (h.trans J.map_zero.symm))
    have hpos := real_inner_self_pos.mpr hjp
    nlinarith
  · intro u hau hnull
    rw [contactForm_eval] at hau
    have hJu : inner ℝ (p : H) (J (push p u)) = 0 := by
      have h := hSk (p : H) (push p u)
      linarith
    obtain ⟨v,hv⟩ := mem_push_range (n := n) p (J (push p u)) hJu
    have hav : Form.eval₁ (contactForm J) p v = 0 := by
      rw [contactForm_eval,hv,hO]
      exact mul_eq_zero_of_right _ (push_perp (n := n) p u)
    have hd := hnull v hav
    rw [contactForm_exterior J hSk,hv] at hd
    have hzero : J (push p u) = 0 := (inner_self_eq_zero).mp hd
    have hpu : push p u = 0 := hi (hzero.trans J.map_zero.symm)
    exact push_injective (n := n) p (hpu.trans (push p).map_zero.symm)
end CannasHarness.Smooth.Ch11NativeSphereContact
