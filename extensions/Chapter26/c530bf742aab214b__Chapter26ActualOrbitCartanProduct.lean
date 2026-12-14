import CannasHarness.Chapter22ActualHW17TwoFormCartanThree
import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-! The two relevant evaluations of a closed form on a true product.
Horizontal moving fields depend on the group model coordinate only. The
vertical vector is an actual constant chart vector, so the two mixed
brackets vanish as derivative identities, not as additional assumptions. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Function
open scoped Topology

namespace CannasHarness.Smooth.Ch26OrbitDescent
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "Alt1" => (F [⋀^Fin 1]→L[ℝ] ℝ)
local notation "Alt2" => (F [⋀^Fin 2]→L[ℝ] ℝ)

/-- The actual alternating two-form, curried with its original slot order. -/
def ch26AltTwoBilinear : Alt2 →L[ℝ] (F →L[ℝ] F →L[ℝ] ℝ) :=
  let ev : Alt1 →L[ℝ] (F →L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap
  ((ContinuousLinearMap.compL ℝ F Alt1 (F →L[ℝ] ℝ)) ev).comp
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap

theorem ch26AltTwoBilinear_eval (ω : Alt2) (u v : F) :
    ch26AltTwoBilinear ω u v = ω ![u,v] := by
  change ω (Matrix.vecCons u (fun _ : Fin 1 => v)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem ch26AltTwoBilinear_skew (ω : Alt2) (u v : F) :
    ch26AltTwoBilinear ω u v = - ch26AltTwoBilinear ω v u := by
  rw [ch26AltTwoBilinear_eval,ch26AltTwoBilinear_eval]
  have he : (![v,u] : Fin 2 → F) ∘ Equiv.swap 0 1 = ![u,v] := by
    funext i
    fin_cases i <;> simp
  have h := ω.toAlternatingMap.map_swap (![v,u] : Fin 2 → F) (Fin.zero_ne_one)
  rw [he] at h
  exact h

section Product
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "P" => (D × E)
local notation "Ω2" => (P [⋀^Fin 2]→L[ℝ] ℝ)

/-- Actual horizontal field on the product chart. -/
def ch26Horiz (U : D → D) (z : P) : P := (U z.1,0)

/-- The chart Lie bracket of the two horizontal group fields. -/
def ch26ChartBracket (U V : D → D) (x : D) : D :=
  fderiv ℝ V x (U x) - fderiv ℝ U x (V x)

private theorem horiz_hasFDeriv (U : D → D) {x : D} {p : E}
    (hU : DifferentiableAt ℝ U x) :
    HasFDerivAt (ch26Horiz (E := E) U)
      (((fderiv ℝ U x).comp (ContinuousLinearMap.fst ℝ D E)).prod 0) (x,p) :=
  (hU.hasFDerivAt.comp (x,p) hasFDerivAt_fst).prodMk (hasFDerivAt_const (0 : E) (x,p))

private theorem horiz_fderiv (U : D → D) {x : D} {p : E} (hU : DifferentiableAt ℝ U x)
    (z : P) : fderiv ℝ (ch26Horiz U) (x,p) z = (fderiv ℝ U x z.1,0) :=
  DFunLike.congr_fun (horiz_hasFDeriv (p := p) U hU).fderiv z

private theorem horiz_bracket (U V : D → D) {x : D} {p : E}
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x) :
    fderiv ℝ (ch26Horiz V) (x,p) (ch26Horiz U (x,p)) -
      fderiv ℝ (ch26Horiz U) (x,p) (ch26Horiz V (x,p)) =
        ((ch26ChartBracket U V x,0) : P) := by
  rw [horiz_fderiv V hV,horiz_fderiv U hU]
  simp [ch26Horiz,ch26ChartBracket]

private theorem horizontal_deriv_zero {φ : P → ℝ} {x : D} {p : E}
    (hφ : DifferentiableAt ℝ φ (x,p)) {c : ℝ}
    (hc : (fun y : D => φ (y,p)) =ᶠ[𝓝 x] fun _ => c) (u : D) :
    fderiv ℝ φ (x,p) (u,0) = 0 := by
  have hi := hφ.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x p)
  have hc' := hc.fderiv_eq (𝕜 := ℝ)
  have hi' : fderiv ℝ (fun y : D => φ (y,p)) x = _ := hi.fderiv
  rw [hi',fderiv_const_apply] at hc'
  exact DFunLike.congr_fun hc' u

private theorem vertical_deriv {φ : P → ℝ} {x : D} {p : E}
    (hφ : DifferentiableAt ℝ φ (x,p)) (v : E) :
    fderiv ℝ (fun q : E => φ (x,q)) p v = fderiv ℝ φ (x,p) (0,v) :=
  DFunLike.congr_fun (hφ.hasFDerivAt.comp p (hasFDerivAt_prodMk_right (𝕜 := ℝ) x p)).fderiv v

private theorem twoEval_diff {ω : P → Ω2} {U V : P → P} {z : P}
    (hω : DifferentiableAt ℝ ω z) (hU : DifferentiableAt ℝ U z)
    (hV : DifferentiableAt ℝ V z) : DifferentiableAt ℝ (fun q => ω q ![U q,V q]) z := by
  refine hω.continuousAlternatingMap_apply (fun i => ?_)
  fin_cases i
  · exact hU
  · exact hV

private def cartan_product {ω : P → Ω2} {U V W : P → P} {z : P}
    (hω : DifferentiableAt ℝ ω z) (hU : DifferentiableAt ℝ U z)
    (hV : DifferentiableAt ℝ V z) (hW : DifferentiableAt ℝ W z) :=
  Ch22HW17.actual_extDeriv_two_apply_three_fields (ch26AltTwoBilinear (ω z))
    (fun a b => (ch26AltTwoBilinear_eval _ a b).symm)
    (ch26AltTwoBilinear_skew (ω z)) hω hU hV hW

/-- Three actual horizontal fields give the Chevalley–Eilenberg signed
identity when the three coefficient functions are locally invariant in
the horizontal direction. -/
theorem ch26_closed_product_three_horizontal
    {ω : P → Ω2} {x : D} {p : E} (U V W : D → D)
    (hω : DifferentiableAt ℝ ω (x,p)) (hclosed : extDeriv ω (x,p) = 0)
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x)
    (hW : DifferentiableAt ℝ W x)
    (hcVW : (fun y : D => ω (y,p) ![(V y,0),(W y,0)]) =ᶠ[𝓝 x]
      fun _ => ω (x,p) ![(V x,0),(W x,0)])
    (hcUW : (fun y : D => ω (y,p) ![(U y,0),(W y,0)]) =ᶠ[𝓝 x]
      fun _ => ω (x,p) ![(U x,0),(W x,0)])
    (hcUV : (fun y : D => ω (y,p) ![(U y,0),(V y,0)]) =ᶠ[𝓝 x]
      fun _ => ω (x,p) ![(U x,0),(V x,0)]) :
    -ω (x,p) ![(ch26ChartBracket U V x,0),(W x,0)] +
      ω (x,p) ![(ch26ChartBracket U W x,0),(V x,0)] -
      ω (x,p) ![(ch26ChartBracket V W x,0),(U x,0)] = 0 := by
  have u := (horiz_hasFDeriv (p := p) U hU).differentiableAt
  have v := (horiz_hasFDeriv (p := p) V hV).differentiableAt
  have w := (horiz_hasFDeriv (p := p) W hW).differentiableAt
  have e := cartan_product hω u v w
  have e₁ : fderiv ℝ (fun t => ω t ![ch26Horiz V t,ch26Horiz W t]) (x,p)
      (ch26Horiz U (x,p)) = 0 := horizontal_deriv_zero (twoEval_diff hω v w) hcVW (U x)
  have e₂ : fderiv ℝ (fun t => ω t ![ch26Horiz U t,ch26Horiz W t]) (x,p)
      (ch26Horiz V (x,p)) = 0 := horizontal_deriv_zero (twoEval_diff hω u w) hcUW (V x)
  have e₃ : fderiv ℝ (fun t => ω t ![ch26Horiz U t,ch26Horiz V t]) (x,p)
      (ch26Horiz W (x,p)) = 0 := horizontal_deriv_zero (twoEval_diff hω u v) hcUV (W x)
  rw [hclosed,e₁,e₂,e₃,
    horiz_bracket U V hU hV,horiz_bracket U W hU hW,horiz_bracket V W hV hW] at e
  simpa only [ch26Horiz,ch26AltTwoBilinear_eval,ContinuousAlternatingMap.coe_zero,Pi.zero_apply,sub_zero,zero_add,zero_sub] using e.symm

/-- The vertical derivative of the actual horizontal coefficient has the
positive Hamiltonian contraction sign for the original order of slots. -/
theorem ch26_closed_product_two_horizontal_one_vertical
    {ω : P → Ω2} {x : D} {p : E} (U V : D → D) (w : E)
    (hω : DifferentiableAt ℝ ω (x,p)) (hclosed : extDeriv ω (x,p) = 0)
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x)
    (hcV : (fun y : D => ω (y,p) ![(V y,0),(0,w)]) =ᶠ[𝓝 x]
      fun _ => ω (x,p) ![(V x,0),(0,w)])
    (hcU : (fun y : D => ω (y,p) ![(U y,0),(0,w)]) =ᶠ[𝓝 x]
      fun _ => ω (x,p) ![(U x,0),(0,w)]) :
    fderiv ℝ (fun q : E => ω (x,q) ![(U x,0),(V x,0)]) p w =
      ω (x,p) ![(ch26ChartBracket U V x,0),(0,w)] := by
  have u := (horiz_hasFDeriv (p := p) U hU).differentiableAt
  have v := (horiz_hasFDeriv (p := p) V hV).differentiableAt
  have z : DifferentiableAt ℝ (fun _ : P => ((0,w) : P)) (x,p) := differentiableAt_const _
  have e := cartan_product hω u v z
  have e₁ : fderiv ℝ (fun t => ω t ![ch26Horiz V t,(0,w)]) (x,p)
      (ch26Horiz U (x,p)) = 0 := horizontal_deriv_zero (twoEval_diff hω v z) hcV (U x)
  have e₂ : fderiv ℝ (fun t => ω t ![ch26Horiz U t,(0,w)]) (x,p)
      (ch26Horiz V (x,p)) = 0 := horizontal_deriv_zero (twoEval_diff hω u z) hcU (V x)
  rw [hclosed,e₁,e₂,
    horiz_bracket U V hU hV,horiz_fderiv U hU (0,w),horiz_fderiv V hV (0,w),
    fderiv_const_apply] at e
  have hzero : ((0,0) : P) = 0 := rfl
  simp only [ContinuousAlternatingMap.coe_zero,Pi.zero_apply,zero_apply,map_zero,hzero,sub_self,
    ch26Horiz,sub_zero,zero_add] at e
  simp only [ch26AltTwoBilinear_eval] at e
  have hv : fderiv ℝ (fun q : E => ω (x,q) ![(U x,0),(V x,0)]) p w =
      fderiv ℝ (fun t => ω t ![(U t.1,0),(V t.1,0)]) (x,p) (0,w) :=
    vertical_deriv (twoEval_diff hω u v) w
  rw [hv]
  apply sub_eq_zero.mp
  simpa only [add_zero] using e.symm
end Product

#print axioms ch26AltTwoBilinear_eval
#print axioms ch26AltTwoBilinear_skew
#print axioms ch26_closed_product_three_horizontal
#print axioms ch26_closed_product_two_horizontal_one_vertical
end CannasHarness.Smooth.Ch26OrbitDescent
