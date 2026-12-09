import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set Metric

namespace CannasHarness.Chapter27SignedPositiveSlice

variable {P N : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

theorem pathConnectedSpace_prod_explicit (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] : PathConnectedSpace (X × Y) where
  nonempty := inferInstance
  joined x y := ⟨(PathConnectedSpace.somePath x.1 y.1).prod
    (PathConnectedSpace.somePath x.2 y.2)⟩

def signedSlice (a b c : ℝ) : Set (P × N) :=
  {z | ‖z.1‖ < a ∧ ‖z.2‖ < b ∧ ‖z.1‖ ^ 2 - ‖z.2‖ ^ 2 = c}

/-- Parametrize the actual positive-height slice by a unit sphere and an open ball. -/
theorem signedSlice_pos_isPathConnected (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hac : c < a ^ 2)
    (hP : 1 < Module.rank ℝ P) :
    IsPathConnected (signedSlice (P := P) (N := N) a b c) := by
  let d := Real.sqrt (a ^ 2 - c)
  have hd : 0 < d := Real.sqrt_pos.2 (sub_pos.2 hac)
  have hd2 : d ^ 2 = a ^ 2 - c := Real.sq_sqrt (sub_nonneg.mpr hac.le)
  let V := ball (0 : N) (min b d)
  let S := sphere (0 : P) 1
  have hV : IsPathConnected V :=
    (convex_ball (0 : N) (min b d)).isPathConnected ⟨0, mem_ball_self (lt_min hb hd)⟩
  have hS : IsPathConnected S := isPathConnected_sphere hP 0 (by norm_num)
  letI : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp hV
  letI : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.mp hS
  letI : PathConnectedSpace (S × V) := pathConnectedSpace_prod_explicit S V
  let R : N → ℝ := fun n ↦ Real.sqrt (c + ‖n‖ ^ 2)
  have hR (n : N) : 0 < R n := Real.sqrt_pos.2 (by positivity)
  have hR2 (n : N) : R n ^ 2 = c + ‖n‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  let G : S × V → P × N := fun z ↦ (R z.2.val • z.1.val, z.2.val)
  have hG : Continuous G := by
    have hn : Continuous (fun z : S × V ↦ z.2.val) := continuous_subtype_val.comp continuous_snd
    have hp : Continuous (fun z : S × V ↦ z.1.val) := continuous_subtype_val.comp continuous_fst
    exact ((Real.continuous_sqrt.comp (continuous_const.add (hn.norm.pow 2))).smul hp).prodMk hn
  have hRange : range G = signedSlice (P := P) (N := N) a b c := by
    ext z
    constructor
    · rintro ⟨⟨p,n⟩, rfl⟩
      have hp : ‖p.val‖ = 1 := by simpa only [S, mem_sphere, dist_zero_right] using p.property
      have hn : ‖n.val‖ < min b d := by simpa only [V, mem_ball, dist_zero_right] using n.property
      have hn' := lt_min_iff.mp hn
      have hrs : ‖R n.val • p.val‖ = R n.val := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hR _), hp, mul_one]
      have hnd := (sq_lt_sq₀ (norm_nonneg n.val) hd.le).2 hn'.2
      have hlt : R n.val < a := (sq_lt_sq₀ (hR _).le ha.le).1 (by rw [hR2]; linarith)
      change ‖R n.val • p.val‖ < a ∧ ‖n.val‖ < b ∧
        ‖R n.val • p.val‖ ^ 2 - ‖n.val‖ ^ 2 = c
      rw [hrs, hR2]
      exact ⟨hlt, hn'.1, by ring⟩
    · intro hz
      obtain ⟨p,n⟩ := z
      change ‖p‖ < a ∧ ‖n‖ < b ∧ ‖p‖ ^ 2 - ‖n‖ ^ 2 = c at hz
      have hpr : ‖p‖ = R n := by
        have he : ‖p‖ ^ 2 = R n ^ 2 := by rw [hR2]; linarith [hz.2.2]
        nlinarith [norm_nonneg p, (hR n).le]
      have hnd : ‖n‖ < d := (sq_lt_sq₀ (norm_nonneg n) hd.le).1 (by
        rw [hd2]
        have ha' := (sq_lt_sq₀ (norm_nonneg p) ha.le).2 hz.1
        linarith [hz.2.2])
      have hnV : n ∈ V := by
        simpa only [V, mem_ball, dist_zero_right] using lt_min hz.2.1 hnd
      have hpS : (R n)⁻¹ • p ∈ S := by
        change (R n)⁻¹ • p ∈ sphere (0 : P) 1
        rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (hR n)), hpr, inv_mul_cancel₀ (ne_of_gt (hR n))]
      refine ⟨(⟨_,hpS⟩,⟨n,hnV⟩), ?_⟩
      change (R n • ((R n)⁻¹ • p), n) = (p,n)
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (hR n)), one_smul]
  rw [← hRange]
  exact isPathConnected_range hG

end CannasHarness.Chapter27SignedPositiveSlice
