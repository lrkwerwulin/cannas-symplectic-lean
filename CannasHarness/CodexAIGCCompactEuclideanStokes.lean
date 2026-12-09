import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.FDeriv.Const

/-! Euclidean Stokes for a smooth compactly supported form, with the Lebesgue
integral of its exterior derivative evaluated on the standard frame. -/
namespace CannasHarness.Smooth.CompactEuclideanStokes

open MeasureTheory Set
open scoped BigOperators ContDiff

abbrev Coordinates (n : ℕ) := Fin (n + 1) → ℝ

noncomputable def coordinateFrame (n : ℕ) (i : Fin (n + 1)) : Coordinates n :=
  Pi.single i 1

noncomputable def signedCoefficient {n : ℕ}
    (η : Coordinates n → Coordinates n [⋀^Fin n]→L[ℝ] ℝ)
    (i : Fin (n + 1)) (x : Coordinates n) : ℝ :=
  (-1 : ℝ) ^ i.val * η x (i.removeNth (coordinateFrame n))

private theorem signedCoefficient_contDiff {n : ℕ}
    {η : Coordinates n → Coordinates n [⋀^Fin n]→L[ℝ] ℝ}
    (hη : ContDiff ℝ ∞ η) (i : Fin (n + 1)) :
    ContDiff ℝ ∞ (signedCoefficient η i) := by
  change ContDiff ℝ ∞ (fun x => (-1 : ℝ) ^ i.val * η x (i.removeNth (coordinateFrame n)))
  simpa only [Function.comp_apply, smul_eq_mul, ContinuousAlternatingMap.apply_apply] using
    ((ContinuousAlternatingMap.apply ℝ (Coordinates n) ℝ
      (i.removeNth (coordinateFrame n))).contDiff.comp hη).const_smul ((-1 : ℝ) ^ i.val)

theorem extDeriv_coordinate_divergence {n : ℕ}
    {η : Coordinates n → Coordinates n [⋀^Fin n]→L[ℝ] ℝ}
    {x : Coordinates n} (hη : DifferentiableAt ℝ η x) :
    extDeriv η x (coordinateFrame n) =
      ∑ i : Fin (n + 1), fderiv ℝ (signedCoefficient η i) x (coordinateFrame n i) := by
  rw [extDeriv_apply hη]
  apply Finset.sum_congr rfl
  intro i _
  have hd : DifferentiableAt ℝ (fun y => η y (i.removeNth (coordinateFrame n))) x :=
    (ContinuousAlternatingMap.apply ℝ (Coordinates n) ℝ
      (i.removeNth (coordinateFrame n))).differentiableAt.comp x hη
  change _ = fderiv ℝ ((-1 : ℝ) ^ i.val •
    (fun y => η y (i.removeNth (coordinateFrame n)))) x (coordinateFrame n i)
  rw [fderiv_const_smul hd]
  simp [zsmul_eq_mul, Int.cast_pow]

private theorem signedCoefficient_tsupport_subset {n : ℕ}
    (η : Coordinates n → Coordinates n [⋀^Fin n]→L[ℝ] ℝ) (i : Fin (n + 1)) :
    tsupport (signedCoefficient η i) ⊆ tsupport η := by
  apply closure_mono
  intro x hx
  change signedCoefficient η i x ≠ 0 at hx
  change η x ≠ 0
  intro h
  exact hx (by simp [signedCoefficient, h])

theorem integral_extDeriv_eq_zero {n : ℕ}
    (η : Coordinates n → Coordinates n [⋀^Fin n]→L[ℝ] ℝ)
    (hη : ContDiff ℝ ∞ η) (hcompact : HasCompactSupport η) :
    (∫ x : Coordinates n, extDeriv η x (coordinateFrame n)) = 0 := by
  obtain ⟨R, hR, hsub⟩ :=
    hcompact.isBounded.subset_ball_lt 0 (0 : Coordinates n)
  let a : Coordinates n := fun _ => -R
  let b : Coordinates n := fun _ => R
  have hab : a ≤ b := fun _ => by dsimp [a, b]; linarith
  let f := signedCoefficient η
  let F : Coordinates n → ℝ := fun x =>
    ∑ i : Fin (n + 1), fderiv ℝ (f i) x (coordinateFrame n i)
  have hnorm (x : Coordinates n) (hx : x ∈ tsupport η) : ‖x‖ < R := by
    simpa [Metric.mem_ball, dist_zero_right] using hsub hx
  have hsmall (x : Coordinates n) (hx : x ∈ tsupport η) (i : Fin (n + 1)) :
      |x i| < R :=
    (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans_lt (hnorm x hx)
  have hmem : tsupport η ⊆ Icc a b := by
    intro x hx
    exact ⟨fun i => (abs_lt.mp (hsmall x hx i)).1.le,
      fun i => (abs_lt.mp (hsmall x hx i)).2.le⟩
  have hzero (i : Fin (n + 1)) (x : Coordinates n)
      (hx : x ∉ tsupport η) : f i x = 0 := by
    by_contra hn
    exact hx (signedCoefficient_tsupport_subset η i
      (subset_closure (show x ∈ Function.support (f i) from hn)))
  have habs (i : Fin (n + 1)) (x : Coordinates n) (hx : |x i| = R) : f i x = 0 := by
    apply hzero i x
    intro hx'
    exact (hsmall x hx' i).ne hx
  have hFoff (x : Coordinates n) (hx : x ∉ Icc a b) : F x = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hn : x ∉ tsupport (f i) := fun h => hx (hmem (signedCoefficient_tsupport_subset η i h))
    rw [fderiv_of_notMem_tsupport ℝ hn]
    rfl
  have hFc : Continuous F :=
    continuous_finsetSum _ fun i _ =>
      ((signedCoefficient_contDiff hη i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hbox := integral_divergence_of_hasFDerivAt_off_countable' a b hab f
    (fun i x => fderiv ℝ (f i) x) ∅ Set.countable_empty
    (fun i => (signedCoefficient_contDiff hη i).continuous.continuousOn)
    (fun x _ i => ((signedCoefficient_contDiff hη i).differentiable (by simp)
      x).hasFDerivAt)
    (hFc.continuousOn.integrableOn_compact isCompact_Icc)
  have hfront (i : Fin (n + 1)) (y : Fin n → ℝ) : f i (i.insertNth (b i) y) = 0 :=
    habs i _ (by simp [b, abs_of_pos hR])
  have hback (i : Fin (n + 1)) (y : Fin n → ℝ) : f i (i.insertNth (a i) y) = 0 :=
    habs i _ (by simp [a, abs_of_pos hR])
  have hboxzero : (∫ x in Icc a b, F x) = 0 := by
    simpa only [F, coordinateFrame, hfront, hback, integral_zero, sub_self, Finset.sum_const_zero] using hbox
  have hid : (fun x => extDeriv η x (coordinateFrame n)) = F :=
    funext (fun x => extDeriv_coordinate_divergence (hη.differentiable (by simp) x))
  rw [hid, ← setIntegral_eq_integral_of_forall_compl_eq_zero hFoff]
  exact hboxzero

#print axioms extDeriv_coordinate_divergence
#print axioms integral_extDeriv_eq_zero

end CannasHarness.Smooth.CompactEuclideanStokes
