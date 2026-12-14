import CannasHarness.Chapter11ActualS3SignedExteriorChain
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Tactic.FinCases

/-! Native signed radial identity for the real three-dimensional
stereographic coordinates. The genuine alternating exterior of a
smooth two-form, not a scalar proxy, supplies the cyclic derivative
term. The primitive integrand is the actual covector t times omega at p+t(x-p), with first slot x-p. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4250000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3RadialTwo
open Ch11ActualS3PrimitiveCoordinates
open scoped ContDiff

abbrev AltThree := X [⋀^Fin 3]→L[ℝ] ℝ

def actualCoordinateExteriorTwo (Ω : X → AltTwo) (x : X) : AltThree :=
  ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ Ω x)

def actualTwoContract : AltTwo →L[ℝ] (X →L[ℝ] Cov) :=
  let C : AltTwo →ₗᵢ[ℝ] (X →L[ℝ] AltOne) := ContinuousAlternatingMap.curryLeftLI
  let L : Cov ≃ₗᵢ[ℝ] AltOne := ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)
  (ContinuousLinearMap.compL ℝ X AltOne Cov L.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    |>.comp C.toContinuousLinearMap

theorem actual_two_contract_apply (B : AltTwo) (u v : X) :
    actualTwoContract B u v = B ![u,v] := by
  change B (Matrix.vecCons u (fun _ : Fin 1 => v)) = _
  apply congrArg (fun a : Fin 2 → X => B a)
  funext j
  fin_cases j <;> rfl

theorem actual_two_slots_swap (B : AltTwo) (u v : X) :
    B ![v,u] = -B ![u,v] := by
  have he : (![u,v] : Fin 2 → X) ∘ Equiv.swap 0 1 = ![v,u] := by
    funext j
    fin_cases j <;> rfl
  have h := B.toAlternatingMap.map_swap ![u,v] (show (0 : Fin 2) ≠ 1 by decide)
  rw [he] at h
  exact h

theorem actual_exterior_two_on_true_slots (Ω : X → AltTwo) (x u v w : X) :
    actualCoordinateExteriorTwo Ω x ![u,v,w] =
      fderiv ℝ Ω x u ![v,w] - fderiv ℝ Ω x v ![u,w] +
        fderiv ℝ Ω x w ![u,v] := by
  have h0 : Fin.removeNth (0 : Fin 3) ![u,v,w] = ![v,w] := by
    funext j
    fin_cases j <;> rfl
  have h1 : Fin.removeNth (1 : Fin 3) ![u,v,w] = ![u,w] := by
    funext j
    fin_cases j <;> rfl
  have h2 : Fin.removeNth (2 : Fin 3) ![u,v,w] = ![u,v] := by
    funext j
    fin_cases j <;> rfl
  rw [actualCoordinateExteriorTwo, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_three,h0,h1,h2]
  change (1 : ℤ) • fderiv ℝ Ω x u ![v,w] +
      (-1 : ℤ) • fderiv ℝ Ω x v ![u,w] +
      (1 : ℤ) • fderiv ℝ Ω x w ![u,v] = _
  simp only [one_zsmul, neg_zsmul, sub_eq_add_neg]

theorem actual_closed_two_slot_cyclic (Ω : X → AltTwo) (x u d v : X)
    (h : actualCoordinateExteriorTwo Ω x = 0) :
    fderiv ℝ Ω x u ![d,v] - fderiv ℝ Ω x v ![d,u] =
      fderiv ℝ Ω x d ![u,v] := by
  have he := actual_exterior_two_on_true_slots Ω x u d v
  rw [h] at he
  change (0 : ℝ) = _ at he
  rw [actual_two_slots_swap (fderiv ℝ Ω x v) u d]
  linarith only [he]

def twoRay (p : X) (z : X × ℝ) : X := p + z.2 • (z.1-p)

def radialTwoIntegrand (Ω : X → AltTwo) (p : X) (z : X × ℝ) : Cov :=
  z.2 • actualTwoContract (Ω (twoRay p z)) (z.1-p)

def radialTwoEndpoint (Ω : X → AltTwo) (p : X) (z : X × ℝ) : AltTwo :=
  z.2^2 • Ω (twoRay p z)

def radialTwoEndpointDerivative (Ω : X → AltTwo) (p : X) (z : X × ℝ) : AltTwo :=
  (2*z.2) • Ω (twoRay p z) + z.2^2 • fderiv ℝ Ω (twoRay p z) (z.1-p)

theorem actual_radial_two_integrand_smooth {Ω : X → AltTwo} (hΩ : ContDiff ℝ ∞ Ω) (p : X) :
    ContDiff ℝ ∞ (radialTwoIntegrand Ω p) := by
  have hV : ContDiff ℝ ∞ (fun z : X × ℝ => z.1-p) := contDiff_fst.sub contDiff_const
  have hR : ContDiff ℝ ∞ (twoRay p) := contDiff_const.add (contDiff_snd.smul hV)
  have hC₀ : ContDiff ℝ ∞ (fun B : AltTwo => actualTwoContract B) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := AltTwo) (F := X →L[ℝ] Cov) actualTwoContract
  have hC : ContDiff ℝ ∞ (fun z : X × ℝ => actualTwoContract (Ω (twoRay p z))) :=
    hC₀.comp (hΩ.comp hR)
  exact contDiff_snd.smul (hC.clm_apply hV)

theorem actual_radial_two_endpoint_derivative_continuous {Ω : X → AltTwo}
    (hΩ : ContDiff ℝ ∞ Ω) (p : X) : Continuous (radialTwoEndpointDerivative Ω p) := by
  have hV : Continuous (fun z : X × ℝ => z.1-p) := continuous_fst.sub continuous_const
  have hR : Continuous (twoRay p) := continuous_const.add (continuous_snd.smul hV)
  have hD := (hΩ.continuous_fderiv (by simp)).comp hR
  exact ((continuous_const.mul continuous_snd).smul (hΩ.continuous.comp hR)).add
    ((continuous_snd.pow 2).smul (hD.clm_apply hV))

theorem actual_radial_two_endpoint_has_time_derivative {Ω : X → AltTwo}
    (hΩ : ContDiff ℝ ∞ Ω) (p x : X) (t : ℝ) :
    HasDerivAt (fun s => radialTwoEndpoint Ω p (x,s))
      (radialTwoEndpointDerivative Ω p (x,t)) t := by
  have hR : HasDerivAt (fun s : ℝ => twoRay p (x,s)) (x-p) t := by
    simpa only [twoRay,id_eq,one_smul] using ((hasDerivAt_id t).smul_const (x-p)).const_add p
  have hΩ' := (hΩ.differentiable (by simp) (twoRay p (x,t))).hasFDerivAt.comp_hasDerivAt t hR
  have ht : HasDerivAt (fun s : ℝ => s^2) (2*t) t := by
    simpa using (hasDerivAt_id t).fun_pow 2
  have hΩt : HasDerivAt (fun s : ℝ => Ω (twoRay p (x,s)))
      (fderiv ℝ Ω (twoRay p (x,t)) (x-p)) t := hΩ'
  simpa only [radialTwoEndpoint,radialTwoEndpointDerivative,add_comm] using ht.fun_smul hΩt

theorem actual_radial_two_spatial_derivative_slots {Ω : X → AltTwo}
    (hΩ : ContDiff ℝ ∞ Ω) (p x : X) (t : ℝ) (u v : X) :
    fderiv ℝ (fun y => radialTwoIntegrand Ω p (y,t)) x u v =
      t * Ω (twoRay p (x,t)) ![u,v] +
        t^2 * fderiv ℝ Ω (twoRay p (x,t)) u ![x-p,v] := by
  let I := ContinuousLinearMap.id ℝ X
  have hX : HasFDerivAt (fun y : X => y-p) I x :=
    (hasFDerivAt_id x).sub_const p
  have hR : HasFDerivAt (fun y : X => twoRay p (y,t)) (t • I) x :=
    (hX.const_smul t).const_add p
  have hΩ' := (hΩ.differentiable (by simp) (twoRay p (x,t))).hasFDerivAt.comp x hR
  have hC₀ : HasFDerivAt (fun B : AltTwo => actualTwoContract B) actualTwoContract
      (Ω (twoRay p (x,t))) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := AltTwo) (F := X →L[ℝ] Cov) actualTwoContract
  have hC : HasFDerivAt (fun y : X => actualTwoContract (Ω (twoRay p (y,t))))
      (actualTwoContract.comp ((fderiv ℝ Ω (twoRay p (x,t))).comp (t • I))) x :=
    HasFDerivAt.comp (𝕜 := ℝ) (E := X) (F := AltTwo) (G := X →L[ℝ] Cov)
      (f := fun y : X => Ω (twoRay p (y,t)))
      (g := fun B : AltTwo => actualTwoContract B) x hC₀ hΩ'
  have hD := (hC.clm_apply hX).const_smul t
  change fderiv ℝ (t • fun y : X => actualTwoContract (Ω (twoRay p (y,t))) (y-p)) x u v = _
  rw [hD.fderiv]
  simp only [smul_apply,add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,I,ContinuousLinearMap.id_apply,
    map_smul,actual_two_contract_apply,smul_eq_mul]
  ring

theorem actual_radial_two_signed_spatial_exterior {Ω : X → AltTwo}
    (hΩ : ContDiff ℝ ∞ Ω) (hclosed : ∀ x, actualCoordinateExteriorTwo Ω x = 0)
    (p x : X) (t : ℝ) :
    actualCoordinateExterior (fun y => radialTwoIntegrand Ω p (y,t)) x =
      radialTwoEndpointDerivative Ω p (x,t) := by
  have hs : ContDiff ℝ ∞ (fun y => radialTwoIntegrand Ω p (y,t)) :=
    (actual_radial_two_integrand_smooth hΩ p).comp (contDiff_id.prodMk contDiff_const)
  apply ContinuousAlternatingMap.ext
  intro a
  have ha : (![a 0,a 1] : Fin 2 → X) = a := by
    funext j
    fin_cases j <;> rfl
  rw [← ha]
  rw [actual_coordinate_exterior_on_slots (hs.differentiable (by simp) x)]
  change fderiv ℝ (fun y => radialTwoIntegrand Ω p (y,t)) x (a 0) (a 1) -
    fderiv ℝ (fun y => radialTwoIntegrand Ω p (y,t)) x (a 1) (a 0) = _
  rw [actual_radial_two_spatial_derivative_slots hΩ, actual_radial_two_spatial_derivative_slots hΩ]
  rw [actual_two_slots_swap (Ω (twoRay p (x,t))) (a 0) (a 1)]
  have hcy := actual_closed_two_slot_cyclic Ω (twoRay p (x,t)) (a 0) (x-p) (a 1)
    (hclosed (twoRay p (x,t)))
  have hsigned : t^2 *
      (fderiv ℝ Ω (twoRay p (x,t)) (a 0) ![x-p,a 1] -
        fderiv ℝ Ω (twoRay p (x,t)) (a 1) ![x-p,a 0]) =
      t^2 * fderiv ℝ Ω (twoRay p (x,t)) (x-p) ![a 0,a 1] := congrArg (fun r : ℝ => t^2*r) hcy
  simp only [radialTwoEndpointDerivative,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  linarith only [hsigned]

#print axioms actual_two_contract_apply
#print axioms actual_two_slots_swap
#print axioms actual_exterior_two_on_true_slots
#print axioms actual_closed_two_slot_cyclic
#print axioms actual_radial_two_integrand_smooth
#print axioms actual_radial_two_endpoint_derivative_continuous
#print axioms actual_radial_two_endpoint_has_time_derivative
#print axioms actual_radial_two_spatial_derivative_slots
#print axioms actual_radial_two_signed_spatial_exterior
end CannasHarness.Smooth.Ch11ActualS3RadialTwo
