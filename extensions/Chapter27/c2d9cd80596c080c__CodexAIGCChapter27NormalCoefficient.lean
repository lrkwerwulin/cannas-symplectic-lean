import CannasHarness.CodexAIGCChapter27FlatBaseConstant

/-! The actual weighted normal Hessian as a Banach-valued coefficient.
Its diagonal recovers the scalar difference, not just its Taylor jet. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
attribute [-instance] ContinuousLinearMap.topologicalSpace ContinuousLinearMap.uniformSpace ContinuousLinearMap.toPseudoMetricSpace ContinuousLinearMap.toSeminormedAddCommGroup
open Set
open scoped ContDiff Interval Topology

namespace CannasHarness.Smooth.Ch27NormalCoefficient
open Ch27FlatNormalRays Ch27FlatBaseConstant
variable {K N : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

def weightedRayHessian (f : K × N → ℝ) (b : K) (z : N) (t : ℝ) :
    (K × N) →L[ℝ] (K × N) →L[ℝ] ℝ :=
  (1 - t) • fderiv ℝ (fderiv ℝ f) (normalRay b z t)

def normalBilinearCoefficient (f : K × N → ℝ) (b : K) (z : N) : N →L[ℝ] N →L[ℝ] ℝ :=
  let j := ContinuousLinearMap.inr ℝ K N
  (∫ t in (0 : ℝ)..1, weightedRayHessian f b z t).bilinearComp j j

theorem weightedRayHessian_continuousOn (f : K × N → ℝ) (s : Set (K × N))
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (b : K) (z : N)
    (hseg : MapsTo (normalRay b z) (uIcc (0 : ℝ) 1) s) :
    ContinuousOn (weightedRayHessian f b z) (uIcc (0 : ℝ) 1) := by
  have h21 : (1 : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have h01 : (0 : WithTop ℕ∞) + 1 ≤ 1 := by simp
  have hD : ContDiffOn ℝ 1 (fderiv ℝ f) s := hf.fderiv_of_isOpen hs h21
  have hDD : ContinuousOn (fderiv ℝ (fderiv ℝ f)) s :=
    (hD.fderiv_of_isOpen hs h01).continuousOn
  have hR : Continuous (normalRay b z) := by unfold normalRay; fun_prop
  exact ((continuous_const.sub continuous_id).continuousOn).smul
      (hDD.comp hR.continuousOn hseg)

theorem normalBilinearCoefficient_apply (f : K × N → ℝ) (s : Set (K × N))
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (b : K) (z : N)
    (hseg : MapsTo (normalRay b z) (uIcc (0 : ℝ) 1) s) (u v : N) :
    normalBilinearCoefficient f b z u v =
      ∫ t in (0 : ℝ)..1,
        (1 - t) * (fderiv ℝ (fderiv ℝ f) (normalRay b z t) (0, u) (0, v)) := by
  have hc := weightedRayHessian_continuousOn f s hs hf b z hseg
  have hi : IntervalIntegrable (weightedRayHessian f b z) MeasureTheory.volume 0 1 :=
    hc.intervalIntegrable
  have hci : IntervalIntegrable (fun t ↦ weightedRayHessian f b z t (0, u))
      MeasureTheory.volume 0 1 :=
    (hc.clm_apply (continuousOn_const (c := ((0, u) : K × N)))).intervalIntegrable
  change ((∫ t in (0 : ℝ)..1, weightedRayHessian f b z t) (0, u)) (0, v) = _
  rw [ContinuousLinearMap.intervalIntegral_apply hi, ContinuousLinearMap.intervalIntegral_apply hci]
  simp only [weightedRayHessian, smul_apply, smul_eq_mul]

theorem normalBilinearCoefficient_recovers_scalar (f : K × N → ℝ) (s : Set (K × N))
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (U : Set K) (hU : IsOpen U)
    (hconv : Convex ℝ U) (hmap : ∀ b ∈ U, (b, (0 : N)) ∈ s)
    (hcrit : ∀ b ∈ U, fderiv ℝ f (b, 0) = 0)
    (hU0 : (0 : K) ∈ U) (b : K) (hb : b ∈ U) (z : N)
    (hseg : MapsTo (normalRay b z) (uIcc (0 : ℝ) 1) s) :
    f (b, z) - f (0, 0) = normalBilinearCoefficient f b z z z := by
  rw [normalBilinearCoefficient_apply f s hs hf b z hseg]
  exact normalRay_taylorIntegral_from_center f s hs hf U hU hconv hmap hcrit hU0 b hb z hseg

theorem normalBilinearCoefficient_symmetric (f : K × N → ℝ) (s : Set (K × N))
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (b : K) (z : N)
    (hseg : MapsTo (normalRay b z) (uIcc (0 : ℝ) 1) s) (u v : N) :
    normalBilinearCoefficient f b z u v = normalBilinearCoefficient f b z v u := by
  rw [normalBilinearCoefficient_apply f s hs hf b z hseg u v,
      normalBilinearCoefficient_apply f s hs hf b z hseg v u]
  apply intervalIntegral.integral_congr
  intro t ht
  have hsym := (hf.contDiffAt (hs.mem_nhds (hseg ht))).isSymmSndFDerivAt
    (by simpa using (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
  exact congrArg ((1 - t) * ·) (hsym (0, u) (0, v))

private theorem normalWeight_integral : (∫ t in (0 : ℝ)..1, (1 - t)) = (1 / 2 : ℝ) := by
  let F : ℝ → ℝ := fun t ↦ t - t ^ 2 / 2
  have hd (t : ℝ) : HasDerivAt F (1 - t) t := by
    have h := (hasDerivAt_id' (𝕜 := ℝ) (x := t)).sub
      (((hasDerivAt_id' (𝕜 := ℝ) (x := t)).pow 2).div_const 2)
    convert h using 1 <;> (first | rfl | ring)
  have hc : Continuous (fun t : ℝ ↦ 1 - t) := continuous_const.sub continuous_id
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hc.intervalIntegrable 0 1)]
  norm_num [F]

theorem normalBilinearCoefficient_at_center (f : K × N → ℝ) (s : Set (K × N))
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (h0 : (0 : K × N) ∈ s) (u v : N) :
    normalBilinearCoefficient f 0 0 u v =
      (1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ f) 0 (0, u) (0, v)) := by
  have hseg : MapsTo (normalRay (0 : K) (0 : N)) (uIcc (0 : ℝ) 1) s := by
    intro t _
    change (0, t • (0 : N)) ∈ s
    rw [smul_zero]
    exact h0
  rw [normalBilinearCoefficient_apply f s hs hf 0 0 hseg u v]
  simp only [normalRay, smul_zero]
  rw [intervalIntegral.integral_mul_const, normalWeight_integral]
  rfl

end CannasHarness.Smooth.Ch27NormalCoefficient
