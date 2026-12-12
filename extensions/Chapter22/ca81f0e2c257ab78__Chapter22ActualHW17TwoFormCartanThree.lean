import Mathlib.Analysis.Calculus.DifferentialForm.Basic

/-! The evaluated degree-two exterior derivative with exactly three
moving vector fields and the stock alternating-map exterior derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Topology
namespace CannasHarness.Smooth.Ch22HW17

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "Alt2" => F [⋀^Fin 2]→L[ℝ] ℝ

private theorem movingTwoEvaluation_derivative
    {ω : F → Alt2} {U V : F → F} {x : F} (B : F →L[ℝ] F →L[ℝ] ℝ)
    (hB : ∀ a b, ω x ![a,b] = B a b)
    (hω : DifferentiableAt ℝ ω x) (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x)
    (v : F) :
    fderiv ℝ (fun t => ω t ![U t,V t]) x v =
      fderiv ℝ ω x v ![U x,V x] + B (fderiv ℝ U x v) (V x) + B (U x) (fderiv ℝ V x v) := by
  let g : Fin 2 → F → F := fun i t => (![U t,V t] : Fin 2 → F) i
  have hg : ∀ i, DifferentiableAt ℝ (g i) x := by
    intro i
    fin_cases i
    · exact hU
    · exact hV
  have h := fderiv_continuousAlternatingMap_apply_apply hω hg v
  rw [Fin.sum_univ_two] at h
  have h0 : Function.update (fun i => g i x) 0 (fderiv ℝ (g 0) x v) =
      ![fderiv ℝ U x v,V x] := by
    funext i
    fin_cases i <;> simp [g]
  have h1 : Function.update (fun i => g i x) 1 (fderiv ℝ (g 1) x v) =
      ![U x,fderiv ℝ V x v] := by
    funext i
    fin_cases i <;> simp [g]
  rw [h0,h1,hB,hB] at h
  exact h.trans (add_assoc _ _ _).symm

theorem actual_extDeriv_two_apply_three_fields
    {ω : F → Alt2} {U V W : F → F} {x : F} (B : F →L[ℝ] F →L[ℝ] ℝ)
    (hB : ∀ a b, ω x ![a,b] = B a b) (hSkew : ∀ a b, B a b = -B b a)
    (hω : DifferentiableAt ℝ ω x) (hU : DifferentiableAt ℝ U x)
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x) :
    extDeriv ω x ![U x,V x,W x] =
      fderiv ℝ (fun t => ω t ![V t,W t]) x (U x) -
      fderiv ℝ (fun t => ω t ![U t,W t]) x (V x) +
      fderiv ℝ (fun t => ω t ![U t,V t]) x (W x) -
      B (fderiv ℝ V x (U x) - fderiv ℝ U x (V x)) (W x) +
      B (fderiv ℝ W x (U x) - fderiv ℝ U x (W x)) (V x) -
      B (fderiv ℝ W x (V x) - fderiv ℝ V x (W x)) (U x) := by
  let a : Fin 3 → F := ![U x,V x,W x]
  have h0 : (0 : Fin 3).removeNth a = ![V x,W x] := by
    funext i
    fin_cases i <;> rfl
  have h1 : (1 : Fin 3).removeNth a = ![U x,W x] := by
    funext i
    fin_cases i <;> rfl
  have h2 : (2 : Fin 3).removeNth a = ![U x,V x] := by
    funext i
    fin_cases i <;> rfl
  change extDeriv ω x a = _
  rw [extDeriv_apply hω,Fin.sum_univ_three,h0,h1,h2,
    movingTwoEvaluation_derivative B hB hω hV hW,
    movingTwoEvaluation_derivative B hB hω hU hW,
    movingTwoEvaluation_derivative B hB hω hU hV]
  simp only [fderiv_continuousAlternatingMap_apply_const_apply hω]
  change ((-1 : ℤ)^0 • fderiv ℝ ω x (U x) ![V x,W x] +
      (-1 : ℤ)^1 • fderiv ℝ ω x (V x) ![U x,W x] +
      (-1 : ℤ)^2 • fderiv ℝ ω x (W x) ![U x,V x]) = _
  rw [hSkew (V x) (fderiv ℝ W x (U x)),
    hSkew (U x) (fderiv ℝ W x (V x)),
    hSkew (U x) (fderiv ℝ V x (W x))]
  norm_num [map_sub,sub_apply]
  abel

#print axioms actual_extDeriv_two_apply_three_fields
end CannasHarness.Smooth.Ch22HW17
