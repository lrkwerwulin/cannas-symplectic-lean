import CannasHarness.CodexAIGCChapter27MomentFlatCombined

/-! The radial first and second derivatives entering the genuine normal Taylor factorization. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace CannasHarness.Smooth.Ch27FlatNormalRays
variable {K N : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

def normalRay (b : K) (z : N) (t : ℝ) : K × N := (b, t • z)

theorem normalRay_hasDerivAt (b : K) (z : N) (t : ℝ) :
    HasDerivAt (normalRay b z) (0, z) t := by
  have hh : HasDerivAt (fun s : ℝ ↦ s • ((0 : K), z)) (0, z) t := by
    simpa only [one_smul] using (hasDerivAt_id' (𝕜 := ℝ) (x := t)).smul_const ((0 : K), z)
  have h := hh.const_add (b, (0 : N))
  change HasDerivAt (fun s : ℝ ↦ (b, s • z)) (0, z) t
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun u ↦ by simp))

theorem normalRay_first_deriv (f : K × N → ℝ) (s : Set (K × N)) (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (b : K) (z : N) (t : ℝ) (ht : normalRay b z t ∈ s) :
    HasDerivAt (f ∘ normalRay b z) (fderiv ℝ f (normalRay b z t) (0, z)) t := by
  have hd := (hf.contDiffAt (hs.mem_nhds ht)).differentiableAt (by simp)
  exact hd.hasFDerivAt.comp_hasDerivAt t (normalRay_hasDerivAt b z t)

theorem normalRay_second_deriv (f : K × N → ℝ) (s : Set (K × N)) (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (b : K) (z : N) (t : ℝ) (ht : normalRay b z t ∈ s) :
    HasDerivAt (deriv (f ∘ normalRay b z))
      (fderiv ℝ (fderiv ℝ f) (normalRay b z t) (0, z) (0, z)) t := by
  let w : K × N := (0, z)
  let A : ((K × N) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
  have h21 : (1 : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hfD := ((hf.contDiffAt (hs.mem_nhds ht)).fderiv_right h21).differentiableAt_one
  have h := A.hasFDerivAt.comp_hasDerivAt t
    (hfD.hasFDerivAt.comp_hasDerivAt t (normalRay_hasDerivAt b z t))
  have hNear : ∀ᶠ u : ℝ in 𝓝 t, normalRay b z u ∈ s :=
    (normalRay_hasDerivAt b z t).continuousAt.eventually (hs.mem_nhds ht)
  have hEq : deriv (f ∘ normalRay b z) =ᶠ[𝓝 t] A ∘ (fderiv ℝ f ∘ normalRay b z) :=
    hNear.mono fun u hu ↦ (normalRay_first_deriv f s hs hf b z u hu).deriv
  exact h.congr_of_eventuallyEq hEq

theorem normalRay_zero_slope (f : K × N → ℝ) (s : Set (K × N)) (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (b : K) (z : N) (hb : (b, 0) ∈ s)
    (hcrit : fderiv ℝ f (b, 0) = 0) :
    deriv (f ∘ normalRay b z) 0 = 0 := by
  have h0 : normalRay b z 0 = (b, 0) := by simp [normalRay]
  have h := (normalRay_first_deriv f s hs hf b z 0 (h0.symm ▸ hb)).deriv
  simpa only [h0, hcrit, zero_apply] using h

end CannasHarness.Smooth.Ch27FlatNormalRays
