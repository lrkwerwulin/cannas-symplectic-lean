import CannasHarness.CodexAIGCUnnumbered16FubiniStudyOverlap

/-! §16.4 Homework 12 item 1, PDF104:b003, actual local Fubini–Study
coefficient and diagonal formulas in the established normalization. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff ComplexConjugate BigOperators
open Set

namespace CannasHarness.Smooth.Ch16LocalFSPositivity

open Ch15CoordinateExtDeriv Ch15WirtingerBasis Ch16FubiniStudyOverlap
open Ch16HolomorphicPullback Ch16ProjectiveOverlap

variable {n : ℕ}
local notation "X" => Ch15Chart n
local notation "J" => (Ch15Wirtinger.mulI (n := n))
local notation "F" k => X [⋀^Fin k]→L[ℝ] ℂ
local notation:max "IP(" x ", " y ")" => inner ℂ (x : X) (y : X)

/-- The denominator in the Fubini–Study potential. -/
def den (z : X) : ℝ := ‖z‖^2+1

theorem den_pos (z : X) : 0 < den z := by unfold den; positivity

private theorem J_sq (v : X) : J (J v) = -v := by
  change Complex.I • (Complex.I • v) = -v
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

private theorem typeOne (L : X →L[ℝ] ℂ) (p q : ℕ) (hpq : p+q=1)
    (hL : ∀ v, L (J v) = Complex.I * ((p : ℂ) - (q : ℂ)) * L v) :
    PointwiseBidegree J p q (ContinuousAlternatingMap.ofSubsingleton ℝ X ℂ (0 : Fin 1) L) := by
  refine ⟨hpq, fun v => ?_⟩
  rw [slotAction, Fin.sum_univ_one]
  change L (Function.update v 0 (J (v 0)) 0) = _
  rw [Function.update_self]
  exact hL (v 0)

private theorem slotAction_two_diagonal (A : F 2) (v : X) :
    slotAction J A ![v,J v] = 0 := by
  rw [slotAction, Fin.sum_univ_two]
  have h0 : Function.update ![v,J v] 0 (J (![v,J v] (0 : Fin 2))) = ![J v,J v] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have h1 : Function.update ![v,J v] 1 (J (![v,J v] (1 : Fin 2))) =
      Function.update ![v,v] 1 ((-1 : ℝ) • v) := by
    funext i
    fin_cases i <;> simp [Function.update, J_sq]
  rw [h0,h1,A.map_update_smul]
  rw [show Function.update ![v,v] 1 v = ![v,v] from Function.update_eq_self 1 ![v,v]]
  rw [A.map_eq_zero_of_eq ![J v,J v] (i := 0) (j := 1) rfl (by decide),
      A.map_eq_zero_of_eq ![v,v] (i := 0) (j := 1) rfl (by decide)]
  simp

/-- The (1,1) projection retains exactly the original value on (v,Jv),
because the other two pointwise types vanish on that pair. -/
theorem mixedComponent_one_diag (A : F 2) (v : X) :
    mixedComponent A (1 : Fin 3) ![v,J v] = A ![v,J v] := by
  have h0 := (mixedComponent_bidegree A (0 : Fin 3)).2 ![v,J v]
  have h2 := (mixedComponent_bidegree A (2 : Fin 3)).2 ![v,J v]
  rw [slotAction_two_diagonal] at h0 h2
  have hzero (r : Fin 3) (hr : r ≠ 1) : mixedComponent A r ![v,J v] = 0 := by
    fin_cases r
    · exact (mul_eq_zero.mp h0.symm).resolve_left (by norm_num [Complex.I_ne_zero])
    · exact (hr rfl).elim
    · exact (mul_eq_zero.mp h2.symm).resolve_left (by norm_num [Complex.I_ne_zero])
  have h := congrArg (fun B : F 2 => B ![v,J v]) (mixedComponent_sum A)
  rw [ContinuousAlternatingMap.sum_apply, Fin.sum_univ_three, hzero 0 (by decide),
    hzero 2 (by decide), zero_add, add_zero] at h
  exact h.symm

/-- Genuine derivative of the real denominator, in terms of the
Hermitian pairing, treated as a real scalar derivative. -/
theorem fderiv_den_apply (z u : X) :
    fderiv ℝ (den (n := n)) z u = 2 * (IP(z, u)).re := by
  have hi := (hasFDerivAt_id (𝕜 := ℝ) z).inner ℂ (hasFDerivAt_id (𝕜 := ℝ) z)
  have hd := (Complex.reCLM.hasFDerivAt.comp z hi).add (hasFDerivAt_const (1 : ℝ) z)
  have heq : den (n := n) =
      (⇑Complex.reCLM ∘ fun y : X => IP(id y, id y)) + (fun _ : X => (1 : ℝ)) := by
    funext y
    exact congrArg (·+1) (inner_self_eq_norm_sq (𝕜 := ℂ) y).symm
  rw [heq, hd.fderiv]
  change (IP(z, u) + IP(u, z)).re + 0 = _
  have hre : (IP(u, z)).re = (IP(z, u)).re := inner_re_symm (𝕜 := ℂ) u z
  rw [Complex.add_re, hre]
  ring

private theorem differentiableAt_den (z : X) : DifferentiableAt ℝ (den (n := n)) z :=
  (((contDiff_norm_sq ℂ).add contDiff_const : ContDiff ℝ ∞ (den (n := n))).differentiable
    (by simp) z)

/-- Literal derivative of log(1+‖z‖²) as a complex-valued potential. -/
theorem fderiv_complexPotential_apply (z u : X) :
    fderiv ℝ (fun y : X => (fsPotential y : ℂ)) z u =
      (IP(z, u) + IP(u, z)) / (den z : ℂ) := by
  have h := ((differentiableAt_den z).hasFDerivAt.log (den_pos z).ne')
  have h' : HasFDerivAt (fun y : X => (fsPotential y : ℂ)) _ z :=
    Complex.ofRealCLM.hasFDerivAt.comp z h
  rw [h'.fderiv]
  change (((den z)⁻¹ * fderiv ℝ (den (n := n)) z u : ℝ) : ℂ) = _
  rw [fderiv_den_apply]
  have hc := Complex.add_conj (IP(z, u))
  rw [inner_conj_symm (𝕜 := ℂ) u z] at hc
  rw [hc]
  push_cast
  ring

/-- The (1,0) logarithmic covector. -/
def logTenCovector (z : X) : X →L[ℝ] ℂ :=
  ((den z : ℂ)⁻¹) • ((innerSL ℂ z).restrictScalars ℝ)

/-- The (0,1) logarithmic covector, with its complex anti-linear slot. -/
def logZeroOneCovector (z : X) : X →L[ℝ] ℂ :=
  ((den z : ℂ)⁻¹) • (Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ z).restrictScalars ℝ))

@[simp] theorem logTenCovector_apply (z u : X) :
    logTenCovector z u = IP(z, u) / (den z : ℂ) := by
  change (den z : ℂ)⁻¹ * IP(z, u) = _
  ring

@[simp] theorem logZeroOneCovector_apply (z u : X) :
    logZeroOneCovector z u = IP(u, z) / (den z : ℂ) := by
  change (den z : ℂ)⁻¹ * conj (IP(z, u)) = _
  rw [inner_conj_symm (𝕜 := ℂ) u z]
  ring

private theorem ten_type (z : X) :
    PointwiseBidegree J 1 0
      (ContinuousAlternatingMap.ofSubsingleton ℝ X ℂ (0 : Fin 1) (logTenCovector z)) := by
  refine typeOne _ 1 0 rfl fun u => ?_
  simp only [logTenCovector_apply]
  change IP(z, (Complex.I • u)) / (den z : ℂ) = _
  rw [inner_smul_right]
  simp
  ring

private theorem zeroOne_type (z : X) :
    PointwiseBidegree J 0 1
      (ContinuousAlternatingMap.ofSubsingleton ℝ X ℂ (0 : Fin 1) (logZeroOneCovector z)) := by
  refine typeOne _ 0 1 rfl fun u => ?_
  simp only [logZeroOneCovector_apply]
  change IP((Complex.I • u), z) / (den z : ℂ) = _
  rw [inner_smul_left]
  simp [Complex.conj_I]
  ring

/-- The actual V43 `delBar` of the local FS potential is the explicit
anti-linear covector ⟨u,z⟩/(1+‖z‖²). -/
theorem delBarScalarWithin_fsPotential_univ (z : X) :
    delBarScalarWithin (fun y : X => (fsPotential y : ℂ)) univ z =
      ContinuousAlternatingMap.ofSubsingleton ℝ X ℂ (0 : Fin 1) (logZeroOneCovector z) := by
  let A := ContinuousAlternatingMap.ofSubsingleton ℝ X ℂ (0 : Fin 1) (logTenCovector z)
  let B := ContinuousAlternatingMap.ofSubsingleton ℝ X ℂ (0 : Fin 1) (logZeroOneCovector z)
  have hd : extDerivWithin (zeroForm (fun y : X => (fsPotential y : ℂ))) univ z = A+B := by
    unfold zeroForm
    rw [extDerivWithin_univ, extDeriv_constOfIsEmpty]
    ext v
    change fderiv ℝ (fun y : X => (fsPotential y : ℂ)) z (v 0) =
      logTenCovector z (v 0) + logZeroOneCovector z (v 0)
    rw [fderiv_complexPotential_apply, logTenCovector_apply, logZeroOneCovector_apply, add_div]
  let a : Fin 2 → F 1 := ![B,A]
  have ha (j : Fin 2) : PointwiseBidegree J j.val (1-j.val) (a j) := by
    fin_cases j
    · exact zeroOne_type z
    · exact ten_type z
  have hs : (∑ j : Fin 2, mixedComponent
      (extDerivWithin (zeroForm (fun y : X => (fsPotential y : ℂ))) univ z) j) = ∑ j, a j := by
    rw [← mixedComponent_sum, hd, Fin.sum_univ_two]
    exact add_comm _ _
  exact congrFun (pointwiseBidegree_sum_unique J _ _ (mixedComponent_bidegree _) ha hs) 0

#print axioms mixedComponent_one_diag
#print axioms fderiv_den_apply
#print axioms fderiv_complexPotential_apply
#print axioms delBarScalarWithin_fsPotential_univ


private theorem delBarFS_differentiable (z : X) :
    DifferentiableAt ℝ (delBarScalarWithin (fun y : X => (fsPotential y : ℂ)) univ) z := by
  let g : X → ℂ := fun y => (fsPotential y : ℂ)
  have hden : ContDiff ℝ ∞ (den (n := n)) := (contDiff_norm_sq ℂ).add contDiff_const
  have hg : ContDiff ℝ ∞ g :=
    Complex.ofRealCLM.contDiff.comp (hden.log (fun y => (den_pos y).ne'))
  let L : ℂ →L[ℝ] F 0 :=
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ X ℂ (Fin 0)).toContinuousLinearEquiv.toContinuousLinearMap
  have hg0 : ContDiff ℝ ∞ (zeroForm g) := L.contDiff.comp hg
  let W : (X →L[ℝ] F 0) →L[ℝ] F 1 := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X ℂ
  have hd : ContDiff ℝ ∞ (extDeriv (zeroForm g)) :=
    W.contDiff.comp (hg0.fderiv_right (by rw [ENat.coe_top_add_one]))
  have hp : ContDiffOn ℝ ∞ (delBarScalarWithin g univ) univ := by
    unfold delBarScalarWithin exteriorComponentWithin mixedComponent groupedMixedWedge
    simp only [extDerivWithin_univ]
    apply ContDiffOn.sum
    intro u _
    exact (contDiffOn_mixedCoefficient hd.contDiffOn u).smul contDiffOn_const
  exact (contDiffOn_univ.mp hp).differentiable (by simp) z

/-- Derivative, in the base variable, of a fixed argument of the actual
logarithmic (0,1)-covector. -/
theorem fderiv_logZeroOne_eval (z u v : X) :
    fderiv ℝ (fun y : X => IP(u, y) / (den y : ℂ)) z v =
      IP(u, v) / (den z : ℂ) -
      (2 * ((IP(z, v)).re : ℂ)) * IP(u, z) / (den z : ℂ)^2 := by
  let L : X →L[ℝ] ℂ := (innerSL ℂ u).restrictScalars ℝ
  have hi := (hasFDerivAt_inv (den_pos z).ne').comp z (differentiableAt_den z).hasFDerivAt
  change HasFDerivAt (fun y : X => (den y)⁻¹) _ z at hi
  have h := hi.fun_smul L.hasFDerivAt
  rw [show (fun y : X => IP(u, y) / (den y : ℂ)) =
      (fun y : X => (den y)⁻¹ • L y) from by
        funext y
        rw [Complex.real_smul]
        change _ = (((den y)⁻¹ : ℝ) : ℂ) * IP(u, y)
        push_cast
        ring, h.fderiv]
  change ((den z)⁻¹ : ℝ) • IP(u, v) +
      ((fderiv ℝ (den (n := n)) z v) • (-(den z ^ 2)⁻¹ : ℝ)) • IP(u, z) = _
  rw [fderiv_den_apply, Complex.real_smul, Complex.real_smul, smul_eq_mul]
  push_cast
  ring

private theorem extDeriv_one_eval_pair (A : X → F 1) (z v w : X) :
    extDeriv A z ![v,w] =
      (fderiv ℝ A z) v ![w] - (fderiv ℝ A z) w ![v] := by
  rw [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have h0 : Fin.removeNth (0 : Fin 2) ![v,w] = ![w] := by
    funext i
    fin_cases i
    rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![v,w] = ![v] := by
    funext i
    fin_cases i
    rfl
  rw [h0,h1]
  change (1 : ℤ) • ((fderiv ℝ A z) v ![w]) + (-1 : ℤ) • ((fderiv ℝ A z) w ![v]) = _
  simp [sub_eq_add_neg]

private theorem localFSForm_eval_pair_raw (z v w : X)
    (hPair : w = J v) :
    localFSForm z ![v,w] =
      (Complex.I/2) * ((IP(w, v) / (den z : ℂ) -
        (2 * ((IP(z, v)).re : ℂ)) * IP(w, z) / (den z : ℂ)^2) -
        (IP(v, w) / (den z : ℂ) -
        (2 * ((IP(z, w)).re : ℂ)) * IP(v, z) / (den z : ℂ)^2)) := by
  subst w
  let A := delBarScalarWithin (fun y : X => (fsPotential y : ℂ)) univ
  change (Complex.I/2) * mixedComponent (extDerivWithin A univ z) (1 : Fin 3) ![v,J v] = _
  rw [extDerivWithin_univ, mixedComponent_one_diag, extDeriv_one_eval_pair]
  rw [← fderiv_continuousAlternatingMap_apply_const_apply (delBarFS_differentiable z),
    ← fderiv_continuousAlternatingMap_apply_const_apply (delBarFS_differentiable z)]
  have h (u : X) : (fun y => A y ![u]) = (fun y => IP(u, y) / (den y : ℂ)) := by
    funext y
    change delBarScalarWithin _ univ y ![u] = _
    rw [delBarScalarWithin_fsPotential_univ]
    exact logZeroOneCovector_apply y u
  rw [h,h,fderiv_logZeroOne_eval,fderiv_logZeroOne_eval]

/-- Exact diagonal coefficient with the book's i/2 normalization and
argument order (v, Jv); the value is real. -/
theorem localFSForm_diagonal (z v : X) :
    localFSForm z ![v,J v] =
      ((‖v‖^2 / den z - ‖IP(z, v)‖^2 / (den z)^2 : ℝ) : ℂ) := by
  rw [localFSForm_eval_pair_raw z v (J v) rfl]
  have hright (u : X) : IP(u, J v) = Complex.I * IP(u, v) := by
    change IP(u, (Complex.I • v)) = _
    rw [inner_smul_right]
  have hleft (u : X) : IP(J v, u) = -Complex.I * IP(v, u) := by
    change IP((Complex.I • v), u) = _
    rw [inner_smul_left]
    simp [Complex.conj_I]
  rw [hleft, hleft, hright, hright]
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← inner_conj_symm (𝕜 := ℂ) v z]
  let a := IP(z,v)
  have hre : (Complex.I * a).re = -a.im := by simp [Complex.mul_re]
  have hcross : (a.re : ℂ) * (-Complex.I * conj a) - ((Complex.I*a).re : ℂ) * conj a =
      -Complex.I * (‖a‖^2 : ℝ) := by
    rw [hre, Complex.sq_norm]
    apply Complex.ext <;>
       simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> ring
  push_cast
  change (Complex.I / 2) * ((-Complex.I * (‖v‖ : ℂ)^2 / (den z : ℂ) -
    2 * (a.re : ℂ) * (-Complex.I * conj a) / (den z : ℂ)^2) -
    (Complex.I * (‖v‖ : ℂ)^2 / (den z : ℂ) -
    2 * ((Complex.I*a).re : ℂ) * conj a / (den z : ℂ)^2)) = _
  calc
    _ = -(Complex.I*Complex.I) * (‖v‖ : ℂ)^2 / (den z : ℂ) -
        Complex.I * ((a.re : ℂ) * (-Complex.I * conj a) -
          ((Complex.I*a).re : ℂ) * conj a) / (den z : ℂ)^2 := by ring
    _ = -(Complex.I*Complex.I) * (‖v‖ : ℂ)^2 / (den z : ℂ) +
        (Complex.I*Complex.I) * (‖a‖ : ℂ)^2 / (den z : ℂ)^2 := by
      rw [hcross]
      push_cast
      ring
    _ = _ := by rw [Complex.I_mul_I]; ring

/-- A quantitative lower bound from Cauchy–Schwarz, not just nonnegativity. -/
theorem localFSForm_diag_lower (z v : X) :
    ‖v‖^2 / (den z)^2 ≤ (localFSForm z ![v,J v]).re := by
  rw [localFSForm_diagonal, Complex.ofReal_re]
  have h := norm_inner_le_norm (𝕜 := ℂ) z v
  have h2 : ‖IP(z,v)‖^2 ≤ ‖z‖^2 * ‖v‖^2 := by
    nlinarith [mul_nonneg (norm_nonneg z) (norm_nonneg v),
      mul_nonneg (sub_nonneg.mpr h) (add_nonneg (norm_nonneg (IP(z,v)))
        (mul_nonneg (norm_nonneg z) (norm_nonneg v)))]
  have hd := den_pos z
  apply (div_le_iff₀ (sq_pos_of_pos hd)).2
  calc
    ‖v‖^2 = ‖v‖^2 * den z - ‖z‖^2 * ‖v‖^2 := by unfold den; ring
    _ ≤ ‖v‖^2 * den z - ‖IP(z,v)‖^2 := sub_le_sub_left h2 _
    _ = (‖v‖^2 / den z - ‖IP(z,v)‖^2 / (den z)^2) * (den z)^2 := by
      field_simp [hd.ne']

theorem localFSForm_diag_pos (z v : X) (hv : v ≠ 0) :
    0 < (localFSForm z ![v,J v]).re :=
  (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hv)) (sq_pos_of_pos (den_pos z))).trans_le
    (localFSForm_diag_lower z v)

#print axioms fderiv_logZeroOne_eval
#print axioms localFSForm_diagonal
#print axioms localFSForm_diag_lower
#print axioms localFSForm_diag_pos

end CannasHarness.Smooth.Ch16LocalFSPositivity
