import Mathlib.Analysis.Normed.Operator.Banach

/-! The differential of the genuine moment-normal collar is a continuous
linear equivalence. This is the split regular-level algebra used by the
local smooth inverse, rather than an assumed invertible derivative.
Cannas Lemma 30.6, p.193 / PDF 201, b005. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
noncomputable section
open ContinuousLinearMap
namespace NativeDHCollarTangentEquivalence

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The level embedding tangent and the actual normalized transverse column. -/
def normalColumn (L : F →L[ℝ] E) (N : E) : (F × ℝ) →L[ℝ] E :=
  L.comp (ContinuousLinearMap.fst ℝ F ℝ) + (ContinuousLinearMap.snd ℝ F ℝ).smulRight N

theorem normalColumn_apply (L : F →L[ℝ] E) (N : E) (q : F × ℝ) :
    normalColumn L N q = L q.1 + q.2 • N := rfl

/-- The exact normal coordinate of the differential is the original
moment derivative. -/
theorem normalColumn_moment (L : F →L[ℝ] E) (N : E) (dμ : E →L[ℝ] ℝ)
    (hL : LinearMap.range L.toLinearMap = LinearMap.ker dμ.toLinearMap)
    (hN : dμ N = 1) (q : F × ℝ) : dμ (normalColumn L N q) = q.2 := by
  have hi : L q.1 ∈ LinearMap.ker dμ.toLinearMap :=
    hL ▸ (show L q.1 ∈ LinearMap.range L.toLinearMap from ⟨q.1,rfl⟩)
  have hz : dμ (L q.1) = 0 := LinearMap.mem_ker.mp hi
  rw [normalColumn_apply,map_add,map_smul,hz,zero_add,hN,smul_eq_mul,mul_one]

/-- The actual level tangent range is the moment kernel and its normal
column has value one, so the complete collar derivative is bijective. -/
theorem normalColumn_bijective (L : F →L[ℝ] E) (N : E) (dμ : E →L[ℝ] ℝ)
    (hInj : Function.Injective L)
    (hL : LinearMap.range L.toLinearMap = LinearMap.ker dμ.toLinearMap)
    (hN : dμ N = 1) : Function.Bijective (normalColumn L N) := by
  refine ⟨?_,?_⟩
  · intro p q h
    have ht : p.2 = q.2 := by
      simpa only [normalColumn_moment L N dμ hL hN] using congrArg dμ h
    apply Prod.ext _ ht
    apply hInj
    rw [normalColumn_apply,normalColumn_apply,ht] at h
    exact add_right_cancel h
  · intro y
    let z := y-dμ y • N
    have hz : z ∈ LinearMap.ker dμ.toLinearMap := LinearMap.mem_ker.mpr (by
      show dμ (y-dμ y • N) = 0
      rw [map_sub,map_smul,smul_eq_mul,hN,mul_one,sub_self])
    obtain ⟨x,hx⟩ := LinearMap.mem_range.mp (hL.symm ▸ hz)
    have he : L x = z := hx
    refine ⟨(x,dμ y),?_⟩
    rw [normalColumn_apply,he,show z = y-dμ y • N from rfl,sub_add_cancel]

variable [CompleteSpace F] [CompleteSpace E]

/-- Exact continuous tangent equivalence and not merely a finite-rank
statement. This uses complete-space duality, available in finite models. -/
def normalColumnEquiv (L : F →L[ℝ] E) (N : E) (dμ : E →L[ℝ] ℝ)
    (hInj : Function.Injective L)
    (hL : LinearMap.range L.toLinearMap = LinearMap.ker dμ.toLinearMap)
    (hN : dμ N = 1) : (F × ℝ) ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofBijective (normalColumn L N)
    (LinearMap.ker_eq_bot.mpr (normalColumn_bijective L N dμ hInj hL hN).1)
    (LinearMap.range_eq_top.mpr (normalColumn_bijective L N dμ hInj hL hN).2)

theorem normalColumnEquiv_apply (L : F →L[ℝ] E) (N : E) (dμ : E →L[ℝ] ℝ)
    (hInj : Function.Injective L)
    (hL : LinearMap.range L.toLinearMap = LinearMap.ker dμ.toLinearMap)
    (hN : dμ N = 1) (q : F × ℝ) :
    normalColumnEquiv L N dμ hInj hL hN q = L q.1 + q.2 • N := rfl

theorem normalColumnEquiv_symm_moment (L : F →L[ℝ] E) (N : E) (dμ : E →L[ℝ] ℝ)
    (hInj : Function.Injective L)
    (hL : LinearMap.range L.toLinearMap = LinearMap.ker dμ.toLinearMap)
    (hN : dμ N = 1) (y : E) :
    ((normalColumnEquiv L N dμ hInj hL hN).symm y).2 = dμ y := by
  let e := normalColumnEquiv L N dμ hInj hL hN
  calc
    (e.symm y).2 = dμ (normalColumn L N (e.symm y)) :=
      (normalColumn_moment L N dμ hL hN (e.symm y)).symm
    _ = dμ y := congrArg dμ (e.apply_symm_apply y)

end NativeDHCollarTangentEquivalence
