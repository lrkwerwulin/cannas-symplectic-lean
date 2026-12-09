import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Linarith

/-! The actual regular-moment transverse direction in a Banach chart.
A supplied transverse C¹ tangent field is genuinely normalized, and
its integral curves translate the actual moment. Existence of compact
equivariant manifold flow is a separate geometric step (Cannas §30.2). -/
set_option autoImplicit false
set_option maxHeartbeats 210000
noncomputable section
open Set
namespace NativeDHNormalizedTransverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalize the actual directional derivative along the given field. -/
def normalize (μ : E → ℝ) (N : E → E) (x : E) : E :=
  (fderiv ℝ μ x (N x))⁻¹ • N x

theorem normalize_derivative (μ : E → ℝ) (N : E → E) (x : E)
    (hN : fderiv ℝ μ x (N x) ≠ 0) :
    fderiv ℝ μ x (normalize μ N x) = 1 := by
  rw [normalize,map_smul,smul_eq_mul,inv_mul_cancel₀ hN]

theorem normalize_C1 {U : Set E} (hU : IsOpen U) (μ : E → ℝ) (N : E → E)
    (hμ : ContDiffOn ℝ 2 μ U) (hN : ContDiffOn ℝ 1 N U)
    (hTrans : ∀ x ∈ U, fderiv ℝ μ x (N x) ≠ 0) :
    ContDiffOn ℝ 1 (normalize μ N) U := by
  have hD : ContDiffOn ℝ 1 (fderiv ℝ μ) U := hμ.fderiv_of_isOpen hU (by norm_num)
  exact (((hD.clm_apply hN).inv hTrans).smul hN)

/-- Around any actual regular point the normalized local C¹ vector
field exists, constructed from a genuine preimage of 1 under dμ. -/
theorem exists_normalized_near_regular {U : Set E} (hU : IsOpen U) (μ : E → ℝ)
    (hμ : ContDiffOn ℝ 2 μ U) (x : E) (hx : x ∈ U)
    (hSur : Function.Surjective (fderiv ℝ μ x)) :
    ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∃ X : E → E, ContDiffOn ℝ 1 X V ∧
      ∀ y ∈ V, fderiv ℝ μ y (X y) = 1 := by
  obtain ⟨v,hv⟩ := hSur 1
  let d (y : E) := fderiv ℝ μ y v
  have hD : ContDiffOn ℝ 1 (fderiv ℝ μ) U := hμ.fderiv_of_isOpen hU (by norm_num)
  have hd : ContinuousOn d U := (hD.clm_apply contDiffOn_const).continuousOn
  let V := U ∩ d ⁻¹' Ioi (0 : ℝ)
  have hV : IsOpen V := hd.isOpen_inter_preimage hU isOpen_Ioi
  have hxV : x ∈ V := ⟨hx,by simpa only [d,mem_preimage,mem_Ioi,hv] using zero_lt_one⟩
  have hNZ (y : E) (hy : y ∈ V) : fderiv ℝ μ y v ≠ 0 :=
    (show 0 < d y from hy.2).ne'
  refine ⟨V,hV,hxV,inter_subset_left,normalize μ (fun _ ↦ v),?_,?_⟩
  · exact normalize_C1 hV μ (fun _ ↦ v) (hμ.mono inter_subset_left) contDiffOn_const hNZ
  · exact fun y hy ↦ normalize_derivative μ (fun _ ↦ v) y (hNZ y hy)

/-- Along every genuine integral curve of the normalized field, the
moment coordinate is translated by exactly the signed time interval. -/
theorem trajectory_translates_moment {U : Set E} (hU : IsOpen U) (μ : E → ℝ)
    (hμ : ContDiffOn ℝ 1 μ U) (N : E → E) (γ : ℝ → E) {a b : ℝ}
    (hN : ∀ x ∈ U, fderiv ℝ μ x (N x) ≠ 0)
    (hγ : ∀ t ∈ Icc a b, γ t ∈ U ∧
      HasDerivWithinAt γ (normalize μ N (γ t)) (Icc a b) t)
    (t : ℝ) (ht : t ∈ Icc a b) : μ (γ t) = μ (γ a) + (t-a) := by
  let f : ℝ → ℝ := μ ∘ γ - id
  have hzero (u : ℝ) (hu : u ∈ Icc a b) : HasDerivWithinAt f 0 (Icc a b) u := by
    have hx := (hγ u hu).1
    have hμ' := ((hμ.differentiableOn one_ne_zero _ hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
    have h := (hμ'.comp_hasDerivWithinAt u (hγ u hu).2).sub (hasDerivWithinAt_id _ _)
    rwa [normalize_derivative μ N _ (hN _ hx),sub_self] at h
  have hn := norm_image_sub_le_of_norm_deriv_le_segment' hzero
    (C := 0) (fun u hu ↦ by simp) t ht
  have he : f t = f a := sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by simpa only [zero_mul] using hn) (norm_nonneg _)))
  simp only [f,Pi.sub_apply,Function.comp_apply,id_eq] at he
  linarith only [he]

end NativeDHNormalizedTransverse
