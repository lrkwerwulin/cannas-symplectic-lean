import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Connected.PathConnected

/-! A supplied indefinite quadratic model in a box of two metric balls.
No assertion of existence of a Morse-Bott normal form. -/
set_option autoImplicit false
set_option warningAsError true
open Set
open scoped unitInterval

namespace CannasHarness.Smooth.Ch27QuadraticSlice

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def quadraticHeight (p : E × F) : ℝ := ‖p.1‖^2 - ‖p.2‖^2

def boxSlice (rp rm t : ℝ) : Set (E × F) :=
  {p | ‖p.1‖ < rp ∧ ‖p.2‖ < rm ∧ quadraticHeight p = t}

theorem zeroSlice_pathConnected {rp rm : ℝ} (hp : 0 < rp) (hm : 0 < rm) :
    IsPathConnected (boxSlice (E := E) (F := F) rp rm 0) := by
  let S := boxSlice (E := E) (F := F) rp rm 0
  have hz : (0 : E × F) ∈ S := by
    exact ⟨by simpa,by simpa,by simp [quadraticHeight]⟩
  have leg (p : E × F) (hx : p ∈ S) : JoinedIn S 0 p := by
    have hC : Continuous (fun s : I ↦ (s : ℝ) • p) :=
      continuous_subtype_val.smul continuous_const
    let γ : Path (0 : E × F) p := ⟨⟨_,hC⟩,by simp,by simp⟩
    refine ⟨γ,fun s ↦ ?_⟩
    change (s : ℝ) • p ∈ S
    obtain ⟨h₁,h₂,hq⟩ := hx
    have hn₁ : ‖((s:ℝ) • p).1‖ = (s:ℝ) * ‖p.1‖ := by
      change ‖(s:ℝ) • p.1‖ = _
      rw [norm_smul,Real.norm_of_nonneg s.2.1]
    have hn₂ : ‖((s:ℝ) • p).2‖ = (s:ℝ) * ‖p.2‖ := by
      change ‖(s:ℝ) • p.2‖ = _
      rw [norm_smul,Real.norm_of_nonneg s.2.1]
    have hsq : ‖p.1‖^2 = ‖p.2‖^2 := sub_eq_zero.mp hq
    refine ⟨?_,?_,?_⟩
    · rw [hn₁]
      exact (mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans_lt h₁
    · rw [hn₂]
      exact (mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans_lt h₂
    · simp only [quadraticHeight,hn₁,hn₂,mul_pow,hsq,sub_self]
  exact isPathConnected_iff.mpr ⟨⟨0,hz⟩,fun x hx y hy ↦ (leg x hx).symm.trans (leg y hy)⟩

noncomputable def scalePositive (t s b : ℝ) : ℝ :=
  Real.sqrt ((t+(s*b)^2)/(t+b^2))

noncomputable def positiveRadial (t s : ℝ) (p : E × F) : E × F :=
  (scalePositive t s ‖p.2‖ • p.1,s • p.2)

theorem scalePositive_bounds {t s b : ℝ} (ht : 0 < t) (hs : s ∈ Icc (0:ℝ) 1) (hb : 0 ≤ b) :
    0 ≤ scalePositive t s b ∧ scalePositive t s b ≤ 1 := by
  have hb' : 0 ≤ s*b := mul_nonneg hs.1 hb
  have hsb : s*b ≤ b := mul_le_of_le_one_left hb hs.2
  have hle : (s*b)^2 ≤ b^2 := pow_le_pow_left₀ hb' hsb _
  have hd : 0 < t+b^2 := add_pos_of_pos_of_nonneg ht (sq_nonneg b)
  have hr : (t+(s*b)^2)/(t+b^2) ≤ 1 := (div_le_one hd).2 (by linarith [hle])
  exact ⟨Real.sqrt_nonneg _,by simpa only [scalePositive, Real.sqrt_one] using Real.sqrt_le_sqrt hr⟩

theorem positiveRadial_mem {rp rm t s : ℝ} (ht : 0 < t)
    (hs : s ∈ Icc (0:ℝ) 1) {p : E × F} (hp : p ∈ boxSlice rp rm t) :
    positiveRadial t s p ∈ boxSlice rp rm t := by
  obtain ⟨h₁,h₂,hq⟩ := hp
  have he : ‖p.1‖^2 = t+‖p.2‖^2 := by
    change ‖p.1‖^2-‖p.2‖^2=t at hq
    linarith
  have hd : 0 < t+‖p.2‖^2 := add_pos_of_pos_of_nonneg ht (sq_nonneg _)
  have hn := scalePositive_bounds ht hs (norm_nonneg p.2)
  have hsq : scalePositive t s ‖p.2‖ ^ 2 = (t+(s*‖p.2‖)^2)/(t+‖p.2‖^2) :=
    Real.sq_sqrt (div_nonneg (add_nonneg ht.le (sq_nonneg _)) hd.le)
  have hU : ‖(positiveRadial t s p).1‖ = scalePositive t s ‖p.2‖ * ‖p.1‖ := by
    change ‖scalePositive t s ‖p.2‖ • p.1‖ = _
    rw [norm_smul,Real.norm_of_nonneg hn.1]
  have hV : ‖(positiveRadial t s p).2‖ = s * ‖p.2‖ := by
    change ‖s • p.2‖ = _
    rw [norm_smul,Real.norm_of_nonneg hs.1]
  refine ⟨?_,?_,?_⟩
  · rw [hU]
    exact (mul_le_of_le_one_left (norm_nonneg _) hn.2).trans_lt h₁
  · rw [hV]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt h₂
  · change ‖(positiveRadial t s p).1‖^2-‖(positiveRadial t s p).2‖^2=t
    rw [hU,hV,mul_pow,hsq,he,div_mul_cancel₀ _ hd.ne']
    ring

end CannasHarness.Smooth.Ch27QuadraticSlice
