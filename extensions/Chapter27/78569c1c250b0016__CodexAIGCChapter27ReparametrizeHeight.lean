import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.OpenPartialHomeomorph.Composition

set_option autoImplicit false
open Set
namespace CannasHarness.Smooth.Ch27ReparametrizeHeight
variable {X E V W : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- An exact vertical linear change of coordinates transports a centered
height formula to its new vertical model without changing the source germ. -/
theorem reparametrize_centered_height (f : X → ℝ) (x : X) (u : E)
    (Q : V → ℝ) (Q' : W → ℝ) (T : V ≃L[ℝ] W) (hQ : ∀ v, Q v = Q' (T v))
    (a : OpenPartialHomeomorph X (E × V)) (hs : x ∈ a.source)
    (ha : a x = (u,0))
    (hheight : ∀ y ∈ a.target, f (a.symm y) - f x = Q y.2) :
    ∃ b : OpenPartialHomeomorph X (E × W), b.source = a.source ∧
      x ∈ b.source ∧ (u,0) ∈ b.target ∧ b x = (u,0) ∧ b.symm (u,0) = x ∧
        (∀ y ∈ b.target, f (b.symm y) - f x = Q' y.2) := by
  let H := (ContinuousLinearEquiv.refl ℝ E).prodCongr T
  let e := H.toHomeomorph.toOpenPartialHomeomorph
  let b := a.trans e
  have hsrc : b.source = a.source := by
    rw [OpenPartialHomeomorph.trans_source]
    change a.source ∩ a ⁻¹' univ = a.source
    simp
  have hb : b x = (u,0) := by
    change H (a x) = _
    rw [ha]
    simp [H, ContinuousLinearEquiv.prodCongr_apply]
  have hs' : x ∈ b.source := hsrc ▸ hs
  have ht' : (u,0) ∈ b.target := hb ▸ b.mapsTo hs'
  refine ⟨b, hsrc, hs', ht', hb, hb ▸ b.left_inv hs', ?_⟩
  intro y hy
  have hy' : H.symm y ∈ a.target := by
    rw [OpenPartialHomeomorph.trans_target] at hy
    exact hy.2
  change f (a.symm (H.symm y)) - f x = Q' y.2
  rw [hheight _ hy', hQ]
  congr 1
  exact congrArg Prod.snd (H.apply_symm_apply y)

end CannasHarness.Smooth.Ch27ReparametrizeHeight
