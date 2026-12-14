import CannasHarness.Chapter24ActualTeardropAngularReturn

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Chapter24ActualTeardropAngularReturnRaw
open Set
open Chapter24WeightedSupportCircle Chapter24WeightedActualProjectivization
  Chapter24EffectiveWeightedProjectivization Chapter24WeightedNegativeLevelSlice
  Chapter24ActualTeardropAngularReturn

theorem original_teardrop_normal_angular_fiber_raw (k : ℕ) (hk : 2 ≤ k) (t : ℝ) :
    letI := normalAction k
    (∀ (g : Residual k) (v : Normal),
      g • v = fderiv ℝ (transverseRotate (![k,1] : Fin 2 → ℕ) 0 (g : RadianGroup)) 0 v) ∧
    ((Quotient.mk (MulAction.orbitRel (Residual k) Normal)
        (fun _ => Complex.exp ((t : ℂ)*Complex.I)) =
      Quotient.mk (MulAction.orbitRel (Residual k) Normal) (fun _ => (1 : ℂ))) ↔
      ∃ m : ℤ, t = (m : ℝ)*(2*Real.pi/(k : ℝ))) := by
  letI := normalAction k
  refine ⟨fun g v => normalAction_eq_native_fderiv k g v,?_⟩
  have hRay (s : ℝ) : normalRay s = fun _ => Complex.exp ((s : ℂ)*Complex.I) := by
    funext j
    exact circlePhase_cast s
  simpa only [normalRayClass,hRay,Complex.ofReal_zero,zero_mul,Complex.exp_zero]
    using actualNormalAngularReturn_iff k hk t

theorem original_teardrop_normal_smallest_positive_raw (k : ℕ) (hk : 2 ≤ k) :
    letI := normalAction k
    IsLeast {t : ℝ | 0 < t ∧
      Quotient.mk (MulAction.orbitRel (Residual k) Normal)
        (fun _ => Complex.exp ((t : ℂ)*Complex.I)) =
      Quotient.mk (MulAction.orbitRel (Residual k) Normal) (fun _ => (1 : ℂ))}
      (2*Real.pi/(k : ℝ)) := by
  letI := normalAction k
  have hRay (s : ℝ) : normalRay s = fun _ => Complex.exp ((s : ℂ)*Complex.I) := by
    funext j
    exact circlePhase_cast s
  simpa only [normalRayClass,hRay,Complex.ofReal_zero,zero_mul,Complex.exp_zero]
    using actualNormalAngularFirstReturn k hk

#print axioms original_teardrop_normal_angular_fiber_raw
#print axioms original_teardrop_normal_smallest_positive_raw
end CannasHarness.Chapter24ActualTeardropAngularReturnRaw
