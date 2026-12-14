import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Degree-two constant pullback calculus with resident stock operators.
The real pullback along a continuous linear operator is a bounded
quadratic. Its exact derivative combines with the stock alternating
Hessian cancellation. No DifferentialForm.Basic import. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000

noncomputable section
open Function Set Filter Asymptotics ContinuousAlternatingMap
open scoped ContDiff BigOperators Topology

namespace CannasHarness.Smooth.HW20ActualRowConstantPullbackCalculus

variable {X E V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem two_ext {a b : E [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ u v, a ![u,v] = b ![u,v]) : a = b := by
  apply ContinuousAlternatingMap.ext
  intro w
  have hw : (![w 0,w 1] : Fin 2 → E) = w := by
    funext i
    fin_cases i <;> rfl
  rw [← hw]
  exact h (w 0) (w 1)

private def pairCLM (a : V [⋀^Fin 2]→L[ℝ] ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
  ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp a.curryLeft

private theorem pairCLM_apply (a : V [⋀^Fin 2]→L[ℝ] ℝ) (u v : V) :
    pairCLM a u v = a ![u,v] := by
  change a.curryLeft u (fun _ : Fin 1 ↦ v) = _
  rw [ContinuousAlternatingMap.curryLeft_apply_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem stock_pullback_slope_pair (a : V [⋀^Fin 2]→L[ℝ] ℝ)
    (L K : E →L[ℝ] V) (u v : E) :
    a.fderivCompContinuousLinearMap L K ![u,v] =
      a ![K u,L v] + a ![L u,K v] := by
  have h₀ : (fun j : Fin 2 ↦ Function.update (fun _ : Fin 2 ↦ L) 0 K j (![u,v] j)) =
      ![K u,L v] := by
    funext j
    fin_cases j <;> simp
  have h₁ : (fun j : Fin 2 ↦ Function.update (fun _ : Fin 2 ↦ L) 1 K j (![u,v] j)) =
      ![L u,K v] := by
    funext j
    fin_cases j <;> simp
  rw [fderivCompContinuousLinearMap_apply,Fin.sum_univ_two,h₀,h₁]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- The stock slope is real continuous linear also in its base
operator in exactly degree two. -/
def degreeTwoPullbackSlope (a : V [⋀^Fin 2]→L[ℝ] ℝ) :
    (E →L[ℝ] V) →L[ℝ] (E →L[ℝ] V) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ := by
  let B : (E →L[ℝ] V) →ₗ[ℝ] (E →L[ℝ] V) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ :=
    { toFun := a.fderivCompContinuousLinearMap
      map_add' := by
        intro L K
        apply ContinuousLinearMap.ext
        intro H
        apply two_ext
        intro u v
        change a.fderivCompContinuousLinearMap (L+K) H ![u,v] =
          a.fderivCompContinuousLinearMap L H ![u,v] + a.fderivCompContinuousLinearMap K H ![u,v]
        rw [stock_pullback_slope_pair a (L+K) H,stock_pullback_slope_pair a L H,
          stock_pullback_slope_pair a K H]
        simp only [← pairCLM_apply,_root_.add_apply,map_add]
        ring
      map_smul' := by
        intro c L
        apply ContinuousLinearMap.ext
        intro H
        apply two_ext
        intro u v
        change a.fderivCompContinuousLinearMap (c • L) H ![u,v] =
          c * a.fderivCompContinuousLinearMap L H ![u,v]
        rw [stock_pullback_slope_pair a (c • L) H,stock_pullback_slope_pair a L H]
        simp only [← pairCLM_apply,_root_.smul_apply,map_smul,smul_eq_mul]
        ring }
  exact LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E →L[ℝ] V)
    (F' := (E →L[ℝ] V) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ) B

theorem degreeTwoPullbackSlope_apply (a : V [⋀^Fin 2]→L[ℝ] ℝ) (L : E →L[ℝ] V) :
    degreeTwoPullbackSlope a L = a.fderivCompContinuousLinearMap L := rfl

theorem degreeTwoPullbackSlope_swap (a : V [⋀^Fin 2]→L[ℝ] ℝ) (L K : E →L[ℝ] V) :
    degreeTwoPullbackSlope a L K = degreeTwoPullbackSlope a K L := by
  apply two_ext
  intro u v
  simp only [degreeTwoPullbackSlope_apply,stock_pullback_slope_pair,add_comm]

theorem degreeTwoPullback_as_quadratic (a : V [⋀^Fin 2]→L[ℝ] ℝ) (L : E →L[ℝ] V) :
    (1/2 : ℝ) • degreeTwoPullbackSlope a L L = a.compContinuousLinearMap L := by
  apply two_ext
  intro u v
  simp only [ContinuousAlternatingMap.smul_apply,degreeTwoPullbackSlope_apply,
    stock_pullback_slope_pair,ContinuousAlternatingMap.compContinuousLinearMap_apply,smul_eq_mul]
  have h : (fun i : Fin 2 ↦ L (![u,v] i)) = ![L u,L v] := by
    funext i
    fin_cases i <;> rfl
  change (1/2 : ℝ) * (a ![L u,L v] + a ![L u,L v]) = a (fun i : Fin 2 ↦ L (![u,v] i))
  rw [h]
  ring

theorem degreeTwoConstantPullback_smoothOn {s : Set X} {D : X → E →L[ℝ] V}
    (a : V [⋀^Fin 2]→L[ℝ] ℝ) (hD : ContDiffOn ℝ ∞ D s) :
    ContDiffOn ℝ ∞ (fun x ↦ a.compContinuousLinearMap (D x)) s := by
  have h := ((degreeTwoPullbackSlope a).contDiff.comp_contDiffOn hD).clm_apply hD
  exact (h.const_smul (1/2 : ℝ)).congr (fun x _ ↦ (degreeTwoPullback_as_quadratic a (D x)).symm)

theorem degreeTwoConstantPullback_hasFDerivAt {D : X → E →L[ℝ] V}
    {D' : X →L[ℝ] E →L[ℝ] V} {x : X} (a : V [⋀^Fin 2]→L[ℝ] ℝ)
    (hD : HasFDerivAt D D' x) :
    HasFDerivAt (fun y ↦ a.compContinuousLinearMap (D y))
      ((a.fderivCompContinuousLinearMap (D x)).comp D') x := by
  let B := degreeTwoPullbackSlope (E := E) a
  have hBD : HasFDerivAt (fun y ↦ B (D y)) (B.comp D') x := by
    apply HasFDerivAtFilter.of_isLittleOTVS
    let ε : X × X → E →L[ℝ] V := fun p ↦ D p.1 - D p.2 - D' (p.1-p.2)
    have hBase : ε =o[ℝ; 𝓝 x ×ˢ pure x] (fun p : X × X ↦ p.1-p.2) :=
      HasFDerivAtFilter.isLittleOTVS (show HasFDerivAtFilter D D' (𝓝 x ×ˢ pure x) from hD)
    have hBig : (fun p ↦ B (ε p)) =O[ℝ; 𝓝 x ×ˢ pure x] ε :=
      ContinuousLinearMap.isBigOTVS_fun_comp (𝕜 := ℝ) (E := E →L[ℝ] V)
        (F := (E →L[ℝ] V) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ) (f := ε) (l := 𝓝 x ×ˢ pure x) B
    refine (hBig.trans_isLittleOTVS hBase).congr_left ?_
    intro p
    simp only [ε,map_sub,ContinuousLinearMap.comp_apply]
  have h := (hBD.clm_apply hD).const_smul (1/2 : ℝ)
  have hFun : ((1/2 : ℝ) • fun y ↦ B (D y) (D y)) = fun y ↦ a.compContinuousLinearMap (D y) := by
    funext y
    exact degreeTwoPullback_as_quadratic a (D y)
  have hMap : (1/2 : ℝ) • ((B (D x)).comp D' + (B.comp D').flip (D x)) =
      (a.fderivCompContinuousLinearMap (D x)).comp D' := by
    apply ContinuousLinearMap.ext
    intro u
    change (1/2 : ℝ) • (B (D x) (D' u) + B (D' u) (D x)) = B (D x) (D' u)
    rw [degreeTwoPullbackSlope_swap a (D' u) (D x),← two_smul ℝ,smul_smul]
    norm_num
  rw [hFun,hMap] at h
  exact h

/-- Exactly the signed standard local exterior operator, with symmetric
true Hessian as the cancelling argument. -/
theorem degreeTwoConstantPullback_exterior_eq_zero (a : V [⋀^Fin 2]→L[ℝ] ℝ)
    {f : E → V} {x : E} (hf : ContDiffAt ℝ ∞ f x) :
    alternatizeUncurryFin (fderiv ℝ (fun y ↦ a.compContinuousLinearMap (fderiv ℝ f y)) x) = 0 := by
  let H := fderiv ℝ (fderiv ℝ f) x
  have h₂ : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hD : HasFDerivAt (fderiv ℝ f) H x :=
    ((hf.fderiv_right (m := 1) (by convert h₂ using 1; norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hSym : ∀ u v, H u v = H v u := hf.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact h₂)
  rw [(degreeTwoConstantPullback_hasFDerivAt a hD).fderiv]
  exact alternatizeUncurryFin_fderivCompContinuousLinearMap_eq_zero a _ hSym

#print axioms degreeTwoPullbackSlope
#print axioms degreeTwoPullback_as_quadratic
#print axioms degreeTwoConstantPullback_smoothOn
#print axioms degreeTwoConstantPullback_hasFDerivAt
#print axioms degreeTwoConstantPullback_exterior_eq_zero
end CannasHarness.Smooth.HW20ActualRowConstantPullbackCalculus
