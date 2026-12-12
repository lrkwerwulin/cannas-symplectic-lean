import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.Compact

/-! Uniform true spacetime derivative estimates for the parameterized
Borel series. Time dilation is only along the first coordinate. This
constructs summably small derivative tails from compact smooth
coefficients rather than assuming the tuning of their radii. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function
open scoped ContDiff BigOperators

namespace CannasHarness.Chapter07ActualBorelTailControl
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "P" => ℝ×E

/-- Only the physical time variable is rescaled. -/
def timeDilation (δ : ℝ) : P→L[ℝ]P :=
  (δ⁻¹ • ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)

theorem timeDilation_apply (δ : ℝ) (z : P) :
    timeDilation δ z=(δ⁻¹*z.1,z.2) := rfl

theorem timeDilation_norm_le {δ : ℝ} (hδ : 0<δ) (hδ1 : δ≤1) :
    ‖(timeDilation δ : P→L[ℝ]P)‖≤δ⁻¹ := by
  have hI : (0:ℝ)≤δ⁻¹ := inv_nonneg.mpr hδ.le
  have hI1 : 1≤δ⁻¹ := by
    rw [←one_div,le_div_iff₀ hδ,one_mul]
    exact hδ1
  apply ContinuousLinearMap.opNorm_le_bound _ hI
  intro z
  rw [timeDilation_apply]
  change max ‖δ⁻¹*z.1‖ ‖z.2‖≤δ⁻¹*‖z‖
  refine max_le_iff.mpr ⟨?_,?_⟩
  · rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg hI]
    exact mul_le_mul_of_nonneg_left (norm_fst_le z) hI
  · exact (norm_snd_le z).trans (le_mul_of_one_le_left (norm_nonneg z) hI1)

def borelScaled (g : P→V) (n : ℕ) (δ : ℝ) : P→V :=
  fun z=>δ^n • g (timeDilation δ z)

theorem borelScaled_smooth (g : P→V) (hg : ContDiff ℝ ∞ g) (n : ℕ) (δ : ℝ) :
    ContDiff ℝ ∞ (borelScaled g n δ) :=
  (hg.comp (timeDilation δ).contDiff).const_smul _

theorem exists_uniform_compact_derivative_bound {g : P→V}
    (hg : ContDiff ℝ ∞ g) (hK : HasCompactSupport g) (k : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ z,‖iteratedFDeriv ℝ k g z‖≤C := by
  let u : P→ℝ := fun z=>‖iteratedFDeriv ℝ k g z‖
  have hu : Continuous u := (hg.continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.mpr le_top)).norm
  obtain ⟨z,hz⟩ := hu.exists_forall_ge_of_hasCompactSupport ((hK.iteratedFDeriv k).norm)
  exact ⟨u z,norm_nonneg _,hz⟩

/-- The exact exponent n−k is retained when bounding the complete
spacetime derivative: spatial directions are NOT rescaled as time. -/
theorem borelScaled_derivative_le_general {g : P→V} (hg : ContDiff ℝ ∞ g) {n k : ℕ}
    {δ : ℝ} (hδ : 0<δ) (hδ1 : δ≤1) {C : ℝ} (hC : 0≤C)
    (hB : ∀ z,‖iteratedFDeriv ℝ k g z‖≤C) (z : P) :
    ‖iteratedFDeriv ℝ k (borelScaled g n δ) z‖≤δ^n*(C*(δ⁻¹)^k) := by
  let L : P→L[ℝ]P := timeDilation δ
  have hkI : (k : ℕ∞ω)≤∞ := by exact WithTop.coe_le_coe.mpr le_top
  have hG := (hg.comp L.contDiff).contDiffAt (x:=z) |>.of_le hkI
  change ‖iteratedFDeriv ℝ k (fun q=>δ^n • (g ∘ L) q) z‖≤_
  rw [iteratedFDeriv_const_smul_apply' hG,L.iteratedFDeriv_comp_right hg z hkI,norm_smul]
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hδ.le _)]
  have hM := (iteratedFDeriv ℝ k g (L z)).norm_compContinuousLinearMap_le
    (fun _ : Fin k=>L)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hM
  calc
    _≤δ^n * (‖iteratedFDeriv ℝ k g (L z)‖*‖L‖^k) :=
      mul_le_mul_of_nonneg_left hM (pow_nonneg hδ.le _)
    _≤δ^n * (C*(δ⁻¹)^k) := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hδ.le _)
      exact mul_le_mul (hB _) (pow_le_pow_left₀ (norm_nonneg _) (timeDilation_norm_le hδ hδ1) _)
        (pow_nonneg (norm_nonneg _) _) hC

theorem borelScaled_derivative_le {g : P→V} (hg : ContDiff ℝ ∞ g) {n k : ℕ} (hk : k≤n)
    {δ : ℝ} (hδ : 0<δ) (hδ1 : δ≤1) {C : ℝ} (hC : 0≤C)
    (hB : ∀ z,‖iteratedFDeriv ℝ k g z‖≤C) (z : P) :
    ‖iteratedFDeriv ℝ k (borelScaled g n δ) z‖≤C*δ^(n-k) := by
  calc
    _≤δ^n*(C*(δ⁻¹)^k) := borelScaled_derivative_le_general hg hδ hδ1 hC hB z
    _=C*δ^(n-k) := by
      rw [pow_sub₀ δ hδ.ne' hk,inv_pow]
      ring

/-- One genuine scale, chosen uniformly for the finitely many orders
k<n, gives the summably small geometric tail bound. -/
theorem exists_actual_borel_scale (g : P→V) (hg : ContDiff ℝ ∞ g) (hK : HasCompactSupport g) (n : ℕ) :
    ∃ δ : ℝ,0<δ ∧ δ≤(1/2:ℝ)^n ∧
      ∀ k<n,∀ z,‖iteratedFDeriv ℝ k (borelScaled g n δ) z‖≤(1/2:ℝ)^n := by
  choose C hC hB using fun k=>exists_uniform_compact_derivative_bound hg hK k
  let B : ℝ := ∑ i∈Finset.range n,C i
  have hBn : 0≤B := Finset.sum_nonneg (fun i _=>hC i)
  have hP : 0<B+1 := by linarith
  let δ : ℝ := (1/2:ℝ)^n/(B+1)
  have hδ : 0<δ := div_pos (pow_pos (by norm_num) _) hP
  have hδB : δ≤(1/2:ℝ)^n :=
    div_le_self (pow_nonneg (by norm_num) _) (by linarith)
  have hδ1 : δ≤1 := hδB.trans (pow_le_one₀ (by norm_num) (by norm_num))
  refine ⟨δ,hδ,hδB,?_⟩
  intro k hk z
  have hSk : C k≤B := Finset.single_le_sum (fun j _=>hC j) (Finset.mem_range.mpr hk)
  have hSub : δ^(n-k)≤δ := by
    simpa only [pow_one] using pow_le_pow_of_le_one hδ.le hδ1
      (show 1≤n-k from Nat.sub_pos_of_lt hk)
  calc
    _≤C k*δ^(n-k) := borelScaled_derivative_le hg hk.le hδ hδ1 (hC k) (hB k) z
    _≤C k*δ := mul_le_mul_of_nonneg_left hSub (hC k)
    _≤(B+1)*δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    _=(1/2:ℝ)^n := by dsimp [δ]; field_simp

#print axioms timeDilation_norm_le
#print axioms exists_uniform_compact_derivative_bound
#print axioms borelScaled_derivative_le
#print axioms exists_actual_borel_scale
end CannasHarness.Chapter07ActualBorelTailControl
