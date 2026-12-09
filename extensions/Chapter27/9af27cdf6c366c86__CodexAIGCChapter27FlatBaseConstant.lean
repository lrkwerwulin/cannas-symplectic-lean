import CannasHarness.CodexAIGCChapter27NormalIntegral

/-! The critical zero section has constant scalar height on any actual open
convex base patch. This identifies the constant in the radial Taylor formula. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set
open scoped ContDiff Interval Topology

namespace CannasHarness.Smooth.Ch27FlatBaseConstant
open Ch27FlatNormalRays Ch27NormalIntegral
variable {K N : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

theorem flatBase_constant (f : K × N → ℝ) (s : Set (K × N)) (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (U : Set K) (hU : IsOpen U) (hconv : Convex ℝ U)
    (hmap : ∀ b ∈ U, (b, (0 : N)) ∈ s)
    (hcrit : ∀ b ∈ U, fderiv ℝ f (b, 0) = 0) (b₀ b : K)
    (hb₀ : b₀ ∈ U) (hb : b ∈ U) : f (b, 0) = f (b₀, 0) := by
  let i : K →L[ℝ] K × N := ContinuousLinearMap.inl ℝ K N
  let g : K → ℝ := f ∘ i
  have hD (u : K) (hu : u ∈ U) : HasFDerivAt g (0 : K →L[ℝ] ℝ) u := by
    have hf' := (hf.contDiffAt (hs.mem_nhds (hmap u hu))).differentiableAt (by simp)
    have h := hf'.hasFDerivAt.comp u i.hasFDerivAt
    change HasFDerivAt g ((fderiv ℝ f (u, 0)).comp i) u at h
    rwa [hcrit u hu, ContinuousLinearMap.zero_comp] at h
  have hg : DifferentiableOn ℝ g U := fun u hu ↦ (hD u hu).differentiableAt.differentiableWithinAt
  have hg0 (u : K) (hu : u ∈ U) : fderivWithin ℝ g U u = 0 :=
    (hD u hu).hasFDerivWithinAt.fderivWithin (hU.uniqueDiffOn u hu)
  exact (hconv.is_const_of_fderivWithin_eq_zero hg hg0 hb₀ hb).symm

theorem normalRay_taylorIntegral_from_center (f : K × N → ℝ) (s : Set (K × N))
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (U : Set K) (hU : IsOpen U)
    (hconv : Convex ℝ U) (hmap : ∀ b ∈ U, (b, (0 : N)) ∈ s)
    (hcrit : ∀ b ∈ U, fderiv ℝ f (b, 0) = 0)
    (hU0 : (0 : K) ∈ U) (b : K) (hb : b ∈ U) (z : N)
    (hseg : MapsTo (normalRay b z) (uIcc (0 : ℝ) 1) s) :
    f (b, z) - f (0, 0) =
      ∫ t in (0 : ℝ)..1, (1 - t) *
        (fderiv ℝ (fderiv ℝ f) (normalRay b z t) (0, z) (0, z)) := by
  rw [← flatBase_constant f s hs hf U hU hconv hmap hcrit 0 b hU0 hb]
  exact normalRay_taylorIntegral f s hs hf b z hseg (hcrit b hb)

end CannasHarness.Smooth.Ch27FlatBaseConstant
