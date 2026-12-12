import CannasHarness.Chapter28ActualFiniteRelativePhaseSampling
import Mathlib.Analysis.InnerProductSpace.Calculus

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology Metric
open scoped ContDiff BigOperators
namespace CannasHarness.Chapter28ActualRelativeWeightedPhaseNormalization
open CannasHarness.Chapter28ActualFiniteMomentPatchWeights
variable {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A weighted genuine within-smooth phase defined on the source
marking can be used in any target patch. The full topological support
is crucial for the relative boundary/corner argument. -/
theorem actualRelativeWeightedOverlapTerm_smooth {S V W : Set E}
    (θ : E→ℝ) (hθ : ContDiff ℝ ∞ θ) (hSupp : tsupport θ⊆V) (hV : IsOpen V)
    (f : E→ℂ) (hf : ContDiffOn ℝ ∞ f ((S∩V)∩W)) :
    ContDiffOn ℝ ∞ (fun x=>θ x • f x) (S∩W) := by
  intro x hx
  by_cases h : x∈tsupport θ
  · have hIn : x∈V := hSupp h
    have hN : ((S∩V)∩W)∈𝓝[S∩W] x := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hIn)] with y hys hyv
      exact ⟨⟨hys.1,hyv⟩,hys.2⟩
    exact hθ.contDiffWithinAt.smul ((hf x ⟨⟨hx.1,hIn⟩,hx.2⟩).mono_of_mem_nhdsWithin hN)
  · have hN : (tsupport θ)ᶜ∈𝓝[S∩W] x :=
      mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds h)
    have hz (y:E) (hy:y∉tsupport θ) : θ y=0 := by
      by_contra! hy'
      exact hy (subset_closure hy')
    have hh : (fun y=>θ y • f y) =ᶠ[𝓝[S∩W] x](fun _=>0) := by
      filter_upwards [hN] with y hy
      rw [hz y hy,zero_smul]
    have h0 : ContDiffWithinAt ℝ ∞ (fun _ : E=>(0:ℂ)) (S∩W) x := contDiff_const.contDiffWithinAt
    exact h0.congr_of_eventuallyEq hh (by rw [hz x h,zero_smul])

/-- Uniform closeness of the actual weighted vectors to one genuine
unit vector keeps their weighted average away from zero. -/
theorem actualFiniteComplexAverage_ne_zero [Fintype A]
    (w : A→ℝ) (u : A→ℂ) (z : Circle)
    (hw : ∀ a,0≤w a) (hOne : ∑ a,w a=1)
    (hNear : ∀ a,w a≠0 → ‖u a-(z:ℂ)‖≤(1/2:ℝ)) :
    (∑ a,w a•u a)≠0 := by
  have hE : (∑ a,w a•u a)-(z:ℂ)=∑ a,w a • (u a-(z:ℂ)) := by
    simp only [smul_sub,Finset.sum_sub_distrib]
    rw [←Finset.sum_smul,hOne,one_smul]
  have hB : ‖(∑ a,w a•u a)-(z:ℂ)‖≤(1/2:ℝ) := by
    rw [hE]
    calc
      ‖∑ a, w a • (u a-(z:ℂ))‖ ≤ ∑ a,‖w a • (u a-(z:ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ a,w a*(1/2:ℝ) := by
        apply Finset.sum_le_sum
        intro a _ha
        by_cases h0 : w a=0
        · simp [h0]
        · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw a)]
          exact mul_le_mul_of_nonneg_left (hNear a h0) (hw a)
      _=(1/2:ℝ) := by rw [←Finset.sum_mul,hOne,one_mul]
  intro h
  rw [h,zero_sub,norm_neg,Circle.norm_coe] at hB
  norm_num at hB

/-- Literal phase normalization of a nonzero complex vector. The
unimportant value at zero is made total by using the unit element. -/
def actualComplexNormalizeToCircle (z : ℂ) : Circle :=
  if hz : z=0 then 1 else
    ⟨z/(‖z‖:ℂ),mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div,Complex.norm_of_nonneg (norm_nonneg z),div_self (norm_ne_zero_iff.mpr hz)])⟩

theorem actualComplexNormalizeToCircle_coe (z : ℂ) (hz : z≠0) :
    (actualComplexNormalizeToCircle z:ℂ)=z/(‖z‖:ℂ) := by
  unfold actualComplexNormalizeToCircle
  rw [dif_neg hz]

theorem actualComplexNormalizeToCircle_unit_mul (r : Circle) (z : ℂ) (hz : z≠0) :
    actualComplexNormalizeToCircle ((r:ℂ)*z)=r*actualComplexNormalizeToCircle z := by
  apply Circle.ext
  rw [actualComplexNormalizeToCircle_coe _ (mul_ne_zero (Circle.coe_ne_zero r) hz),
    Circle.coe_mul,actualComplexNormalizeToCircle_coe z hz,norm_mul,Circle.norm_coe,one_mul,mul_div_assoc]

theorem actualComplexNormalizeToCircle_within_smooth (S : Set E) (f : E→ℂ)
    (hf : ContDiffOn ℝ ∞ f S) (h0 : ∀ x∈S,f x≠0) :
    ContDiffOn ℝ ∞ (fun x=>(actualComplexNormalizeToCircle (f x):ℂ)) S := by
  have hN := Complex.ofRealCLM.contDiff.comp_contDiffOn (hf.norm ℂ h0)
  have hZ : ∀x∈S,(‖f x‖:ℂ)≠0 := fun x hx=>Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (h0 x hx))
  refine (hf.mul (hN.inv hZ)).congr ?_
  intro x hx
  rw [actualComplexNormalizeToCircle_coe _ (h0 x hx),div_eq_mul_inv]
  rfl

end CannasHarness.Chapter28ActualRelativeWeightedPhaseNormalization
