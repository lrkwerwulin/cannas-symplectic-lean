import CannasHarness.CodexAIGCUnnumbered16LocalFSPositivity

/-! Homework 12 item 1, PDF104:b003. The actual local Fubini–Study
form is real-valued, and its unprojected derivative is already type (1,1). -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff ComplexConjugate BigOperators Manifold
open Set

namespace CannasHarness.Smooth.Ch16LocalFSKahler

open Ch15CoordinateExtDeriv Ch15WirtingerBasis Ch16FubiniStudyOverlap
open Ch16HolomorphicPullback Ch16ProjectiveOverlap Ch16LocalFSPositivity

variable {n : ℕ}
local notation "X" => Ch15Chart n
local notation "J" => (Ch15Wirtinger.mulI (n := n))
local notation "F" k => X [⋀^Fin k]→L[ℝ] ℂ
local notation:max "IP(" x ", " y ")" => inner ℂ (x : X) (y : X)

/-- The actual Hermitian kernel of the Fubini–Study metric on the affine
chart, conjugate-linear in the first argument. -/
def hermitianKernel (z v w : X) : ℂ :=
  IP(v,w) / (den z : ℂ) - IP(v,z) * IP(z,w) / (den z : ℂ)^2

def barPotential : X → F 1 :=
  delBarScalarWithin (fun y : X => (fsPotential y : ℂ)) univ

theorem barPotential_smooth : ContDiff ℝ ∞ (barPotential (n := n)) := by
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
  apply contDiffOn_univ.mp
  unfold barPotential delBarScalarWithin exteriorComponentWithin mixedComponent groupedMixedWedge
  simp only [extDerivWithin_univ]
  apply ContDiffOn.sum
  intro u _
  exact (contDiffOn_mixedCoefficient hd.contDiffOn u).smul contDiffOn_const

private theorem extDeriv_one_pair (A : X → F 1) (z v w : X) :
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

private theorem kernel_conj (z v w : X) :
    conj (hermitianKernel z v w) = hermitianKernel z w v := by
  unfold hermitianKernel
  simp only [map_sub, map_div₀, map_mul, map_pow, Complex.conj_ofReal, inner_conj_symm]
  ring

private theorem kernel_mulI_right (z v w : X) :
    hermitianKernel z v (J w) = Complex.I * hermitianKernel z v w := by
  unfold hermitianKernel
  change IP(v, (Complex.I • w)) / (den z : ℂ) -
    IP(v,z) * IP(z, (Complex.I • w)) / (den z : ℂ)^2 = _
  rw [inner_smul_right, inner_smul_right]
  ring

private theorem kernel_mulI_left (z v w : X) :
    hermitianKernel z (J v) w = -Complex.I * hermitianKernel z v w := by
  rw [← kernel_conj z w (J v), kernel_mulI_right, map_mul, Complex.conj_I, kernel_conj]

/-- The genuine exterior derivative of the actual `delBar` potential
has the Hermitian antisymmetrization on every ordered pair. -/
theorem extDeriv_barPotential_pair (z v w : X) :
    extDeriv barPotential z ![v,w] =
      hermitianKernel z w v - hermitianKernel z v w := by
  have hd : DifferentiableAt ℝ barPotential z := (barPotential_smooth.differentiable (by simp)) z
  rw [extDeriv_one_pair,
    ← fderiv_continuousAlternatingMap_apply_const_apply hd,
    ← fderiv_continuousAlternatingMap_apply_const_apply hd]
  have h (u : X) : (fun y => barPotential y ![u]) = (fun y => IP(u, y) / (den y : ℂ)) := by
    funext y
    unfold barPotential
    rw [delBarScalarWithin_fsPotential_univ]
    exact logZeroOneCovector_apply y u
  rw [h,h,fderiv_logZeroOne_eval,fderiv_logZeroOne_eval]
  have hV' : (2 * ((IP(z,v)).re : ℂ)) = IP(z,v) + IP(v,z) := by
    have h := (Complex.add_conj (IP(z,v))).symm
    rw [inner_conj_symm (𝕜 := ℂ) v z] at h
    push_cast at h
    exact h
  have hW' : (2 * ((IP(z,w)).re : ℂ)) = IP(z,w) + IP(w,z) := by
    have h := (Complex.add_conj (IP(z,w))).symm
    rw [inner_conj_symm (𝕜 := ℂ) w z] at h
    push_cast at h
    exact h
  rw [hV',hW']
  unfold hermitianKernel
  ring

/-- There is no loss from the (1,1) projection in the actual FS form. -/
theorem extDeriv_barPotential_bidegree (z : X) :
    PointwiseBidegree J 1 1 (extDeriv barPotential z) := by
  refine ⟨rfl, fun v => ?_⟩
  rw [slotAction, Fin.sum_univ_two]
  have h0 : Function.update v 0 (J (v 0)) = ![J (v 0),v 1] := by
    funext i
    fin_cases i <;> simp [Function.update]
  have h1 : Function.update v 1 (J (v 1)) = ![v 0,J (v 1)] := by
    funext i
    fin_cases i <;> simp [Function.update]
  rw [h0,h1,extDeriv_barPotential_pair,extDeriv_barPotential_pair,
    kernel_mulI_left,kernel_mulI_left,kernel_mulI_right,kernel_mulI_right]
  push_cast
  ring

theorem localFSForm_eq_scaled_extDeriv_barPotential (z : X) :
    localFSForm z = (Complex.I/2) • extDeriv barPotential z := by
  change (Complex.I/2) • mixedComponent (extDerivWithin barPotential univ z) (1 : Fin 3) = _
  rw [extDerivWithin_univ, mixedComponent_eq_ite_of_bidegree (1 : Fin 3)
    (extDeriv_barPotential_bidegree z)]
  simp

private theorem mul_I_half_conj_sub (a : ℂ) :
    (Complex.I / 2) * (conj a - a) = (a.im : ℂ) := by
  apply Complex.ext
  · norm_num [Complex.div_re, Complex.mul_re, Complex.normSq_apply]
    ring
  · norm_num [Complex.div_im, Complex.mul_im, Complex.normSq_apply]

/-- Full-pair reality and the exact Hermitian formula, not just the
diagonal positivity from the prior batch. -/
theorem localFSForm_pair (z v w : X) :
    localFSForm z ![v,w] = ((hermitianKernel z v w).im : ℂ) := by
  rw [localFSForm_eq_scaled_extDeriv_barPotential, ContinuousAlternatingMap.smul_apply,
    extDeriv_barPotential_pair, ← kernel_conj z v w, smul_eq_mul]
  exact mul_I_half_conj_sub _

#print axioms extDeriv_barPotential_pair
#print axioms extDeriv_barPotential_bidegree
#print axioms localFSForm_eq_scaled_extDeriv_barPotential
#print axioms localFSForm_pair


/-- Exterior differentiation commutes with a fixed real-linear map in
the value, including multiplication of complex-valued forms by i. -/
theorem extDeriv_postcompose {G H : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k : ℕ} (L : G →L[ℝ] H) (A : X → X [⋀^Fin k]→L[ℝ] G) (z : X)
    (hA : DifferentiableAt ℝ A z) :
    extDeriv (fun y => L.compContinuousAlternatingMap (A y)) z =
      L.compContinuousAlternatingMap (extDeriv A z) := by
  let P : (X [⋀^Fin k]→L[ℝ] G) →L[ℝ] (X [⋀^Fin k]→L[ℝ] H) :=
    ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ X G H (Fin k) L
  have hp := P.hasFDerivAt.comp z hA.hasFDerivAt
  change extDeriv (P ∘ A) z = _
  rw [extDeriv, extDeriv, hp.fderiv]
  ext v
  simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply, map_sum, map_zsmul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    Function.comp_apply, P, ContinuousLinearMap.compContinuousAlternatingMapCLM_apply_apply]

private def complexScale : ℂ →L[ℝ] ℂ := (Complex.I/2) • ContinuousLinearMap.id ℝ ℂ

private theorem localFSForm_eq_postcompose :
    (localFSForm (n := n)) = fun z => complexScale.compContinuousAlternatingMap (extDeriv barPotential z) := by
  funext z
  rw [localFSForm_eq_scaled_extDeriv_barPotential]
  ext v
  rfl

private theorem extDeriv_bar_smooth : ContDiff ℝ ∞ (fun z : X => extDeriv barPotential z) := by
  let W : (X →L[ℝ] F 1) →L[ℝ] F 2 := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X ℂ
  exact W.contDiff.comp (barPotential_smooth.fderiv_right (by rw [ENat.coe_top_add_one]))

/-- Smoothness for the actual local complex-valued tensor. -/
theorem localFSForm_smooth : ContDiff ℝ ∞ (localFSForm (n := n)) := by
  rw [localFSForm_eq_postcompose]
  exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ X ℂ ℂ (Fin 2) complexScale).contDiff.comp
    extDeriv_bar_smooth

/-- Actual closedness in affine coordinates, using the whole d of the
bar-potential and the genuine local d²=0 theorem. -/
theorem localFSForm_closed (z : X) : extDeriv localFSForm z = 0 := by
  rw [localFSForm_eq_postcompose,
    extDeriv_postcompose complexScale _ z (extDeriv_bar_smooth.differentiable (by simp) z),
    extDeriv_extDeriv_apply (barPotential_smooth.contDiffAt (x := z))
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)]
  ext v
  simp

/-- The real alternating tensor underlying the actual local FS form. -/
def localFSRealForm (z : X) : X [⋀^Fin 2]→L[ℝ] ℝ :=
  Complex.reCLM.compContinuousAlternatingMap (localFSForm z)

theorem localFSRealForm_complexify (z : X) :
    Complex.ofRealCLM.compContinuousAlternatingMap (localFSRealForm z) = localFSForm z := by
  ext v
  have hv : v = ![v 0,v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  change (((localFSForm z ![v 0,v 1]).re : ℝ) : ℂ) = _
  rw [localFSForm_pair, Complex.ofReal_re]

theorem localFSRealForm_smooth : ContDiff ℝ ∞ (localFSRealForm (n := n)) :=
  (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ X ℂ ℝ (Fin 2) Complex.reCLM).contDiff.comp localFSForm_smooth

theorem localFSRealForm_closed (z : X) : extDeriv localFSRealForm z = 0 := by
  unfold localFSRealForm
  rw [extDeriv_postcompose Complex.reCLM _ z (localFSForm_smooth.differentiable (by simp) z),
    localFSForm_closed]
  ext v
  simp

#print axioms extDeriv_postcompose
#print axioms localFSForm_smooth
#print axioms localFSForm_closed
#print axioms localFSRealForm_complexify
#print axioms localFSRealForm_closed


/-- The standard complex structure as an actual native almost-complex
structure on the real manifold underlying the complex chart. -/
def standardChartJ : AlmostComplexStructure X X where
  endomorphism := fun _ => J
  square_neg := fun _ v => by
    change Complex.I • (Complex.I • (show X from v)) = -(show X from v)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  smooth := fun p => by
    have h : TangentEndomorphism.inChart (fun _ : X => J) p = fun _ => J := by
      funext z
      unfold TangentEndomorphism.inChart
      simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm]
      change (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (id : X → X) z).comp
        ((J).comp (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (id : X → X) z)) = J
      rw [mfderiv_id]
      ext u
      rfl
    rw [h]
    exact contDiffOn_const

theorem standardChartJ_integrable : (standardChartJ (n := n)).IsIntegrable := by
  intro p
  have h : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (id : X → X) := contMDiff_id
  refine ⟨n, OpenPartialHomeomorph.refl X, mem_univ p, h.contMDiffOn, h.contMDiffOn, ?_⟩
  intro z _ v
  let L : X →L[ℝ] X := mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (id : X → X) z
  change L (J (show X from v)) = Complex.I • L (show X from v)
  have hL : L = ContinuousLinearMap.id ℝ X := mfderiv_id
  rw [hL]
  rfl

private theorem realForm_self_inChart {k : ℕ} (A : Form X X k) (p : X) :
    Form.inChart A p = A := by
  funext z
  unfold Form.inChart Form.pullback
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_symm]
  change (A z).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (id : X → X) z) = A z
  rw [mfderiv_id]
  ext v
  rfl

private theorem realForm_self_extDeriv {k : ℕ} (A : Form X X k) (z : X) :
    Form.exteriorDerivative A z = extDeriv A z := by
  unfold Form.exteriorDerivative
  rw [realForm_self_inChart, chartAt_self_eq]
  change (extDerivWithin A univ z).compContinuousLinearMap
    (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) (id : X → X) z) = _
  rw [extDerivWithin_univ, mfderiv_id]
  ext v
  rfl

private theorem fsPotential_smooth_real : ContDiff ℝ ∞ (fsPotential (m := n)) :=
  ((contDiff_norm_sq ℂ).add contDiff_const : ContDiff ℝ ∞ (den (n := n))).log
    (fun z => (den_pos z).ne')

private theorem fderiv_fsPotential_real (z u : X) :
    fderiv ℝ (fsPotential (m := n)) z u = 2 * (IP(z,u)).re / den z := by
  have hd : ContDiff ℝ ∞ (den (n := n)) := (contDiff_norm_sq ℂ).add contDiff_const
  have hh := (((hd.differentiable (by simp) z).hasFDerivAt).log (den_pos z).ne')
  change (fderiv ℝ (fun y : X => Real.log (den y)) z) u = _
  rw [hh.fderiv]
  change (den z)⁻¹ * (fderiv ℝ (den (n := n)) z u) = _
  rw [fderiv_den_apply]
  ring

private def reScale : ℂ →L[ℝ] ℝ := Complex.reCLM.comp complexScale

private theorem localFSRealForm_eq_primitive (z : X) :
    localFSRealForm z = extDeriv (fun y => reScale.compContinuousAlternatingMap (barPotential y)) z := by
  rw [extDeriv_postcompose reScale _ z (barPotential_smooth.differentiable (by simp) z)]
  unfold localFSRealForm
  rw [localFSForm_eq_postcompose]
  ext v
  rfl

private theorem realPrimitive_eq_quarter_dComplex (z : X) :
    reScale.compContinuousAlternatingMap (barPotential z) =
      (1/4 : ℝ) • (dComplex standardChartJ fsPotential z) := by
  ext v
  let u := v (0 : Fin 1)
  have hv : v = ![u] := by funext i; fin_cases i; rfl
  rw [hv]
  let L : X →L[ℝ] ℝ := mfderiv 𝓘(ℝ,X) 𝓘(ℝ,ℝ) fsPotential z
  change ((Complex.I / 2) * barPotential z ![u]).re = (1/4 : ℝ) * (-(L (J u)))
  have hb : barPotential z ![u] = IP(u,z) / (den z : ℂ) := by
    unfold barPotential
    rw [delBarScalarWithin_fsPotential_univ]
    exact logZeroOneCovector_apply z u
  have hL : L = fderiv ℝ fsPotential z := mfderiv_eq_fderiv
  rw [hb, hL, fderiv_fsPotential_real]
  have hj : IP(z,J u) = Complex.I * IP(z,u) := by
    change IP(z,(Complex.I • u)) = _
    rw [inner_smul_right]
  have him : (IP(u,z)).im = -(IP(z,u)).im := inner_im_symm (𝕜 := ℂ) u z
  rw [hj, show Complex.I / 2 * (IP(u,z) / (den z : ℂ)) =
      Complex.I * (IP(u,z) / (den z : ℂ)) / ((2 : ℝ) : ℂ) by norm_num; ring]
  simp only [Complex.div_ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, one_mul, zero_sub, Complex.div_ofReal_im, him]
  ring

/-- The actual real form is literally the project's native real
potentialForm, with the exact 1/4 ddᶜ convention. -/
theorem localFSRealForm_eq_potentialForm :
    (localFSRealForm (n := n) : Form X X 2) = potentialForm standardChartJ fsPotential := by
  funext z
  rw [localFSRealForm_eq_primitive]
  let B : X → X [⋀^Fin 1]→L[ℝ] ℝ := dComplex standardChartJ fsPotential
  have hA : (fun y : X => reScale.compContinuousAlternatingMap (barPotential y)) =
      (fun y : X => (1/4 : ℝ) • B y) := funext realPrimitive_eq_quarter_dComplex
  rw [hA]
  calc
    _ = (1/4 : ℝ) • extDeriv B z := extDeriv_fun_smul (1/4 : ℝ) B
    _ = _ := congrArg (fun A : X [⋀^Fin 2]→L[ℝ] ℝ => (1/4 : ℝ) • A)
      (realForm_self_extDeriv (dComplex standardChartJ fsPotential) z).symm

/-- Exact strict plurisubharmonicity in the project's pre-existing
native definition. -/
theorem fsPotential_strictlyPlurisubharmonic :
    IsStrictlyPlurisubharmonic (standardChartJ (n := n)) fsPotential := by
  refine ⟨fsPotential_smooth_real.contMDiff, fun z v hv => ?_⟩
  rw [← localFSRealForm_eq_potentialForm]
  exact localFSForm_diag_pos z v hv

/-- The checked native real local FS form is symplectic. -/
def localFSSymplecticForm : SymplecticForm X X where
  form := localFSRealForm
  isSymplectic := by
    refine ⟨?_,?_,?_⟩
    · intro p
      rw [realForm_self_inChart, chartAt_self_eq]
      exact localFSRealForm_smooth.contDiffOn
    · intro p z _
      rw [realForm_self_inChart, chartAt_self_eq]
      change extDerivWithin localFSRealForm univ z = 0
      rw [extDerivWithin_univ, localFSRealForm_closed]
    · intro z v hv
      by_contra hne
      exact ne_of_gt (localFSForm_diag_pos z v hne) (hv (J v))

#print axioms standardChartJ_integrable
#print axioms localFSRealForm_eq_potentialForm
#print axioms fsPotential_strictlyPlurisubharmonic
#print axioms localFSSymplecticForm


private theorem kernel_add_left (z u v w : X) :
    hermitianKernel z (u+v) w = hermitianKernel z u w + hermitianKernel z v w := by
  unfold hermitianKernel
  rw [inner_add_left, inner_add_left]
  ring

private theorem kernel_add_right (z u v w : X) :
    hermitianKernel z u (v+w) = hermitianKernel z u v + hermitianKernel z u w := by
  unfold hermitianKernel
  rw [inner_add_right, inner_add_right]
  ring

private theorem kernel_real_smul_left (z : X) (c : ℝ) (u v : X) :
    hermitianKernel z (c • u) v = (c : ℂ) * hermitianKernel z u v := by
  unfold hermitianKernel
  change IP((c : ℂ) • u,v) / (den z : ℂ) -
    IP((c : ℂ) • u,z) * IP(z,v) / (den z : ℂ)^2 = _
  rw [inner_smul_left, inner_smul_left]
  simp only [Complex.conj_ofReal]
  ring

private theorem kernel_real_smul_right (z : X) (c : ℝ) (u v : X) :
    hermitianKernel z u (c • v) = (c : ℂ) * hermitianKernel z u v := by
  unfold hermitianKernel
  change IP(u,(c : ℂ) • v) / (den z : ℂ) -
    IP(u,z) * IP(z,(c : ℂ) • v) / (den z : ℂ)^2 = _
  rw [inner_smul_right, inner_smul_right]
  ring

/-- Real part of the actual Hermitian kernel gives the native metric. -/
def fsBilin (z : X) : LinearMap.BilinForm ℝ X :=
  LinearMap.mk₂ ℝ (fun u v => (hermitianKernel z u v).re)
    (by intro u v w; rw [kernel_add_left,Complex.add_re])
    (by intro c u v; rw [kernel_real_smul_left]; simp [Complex.mul_re,smul_eq_mul])
    (by intro u v w; rw [kernel_add_right,Complex.add_re])
    (by intro c u v; rw [kernel_real_smul_right]; simp [Complex.mul_re,smul_eq_mul])

theorem fsBilin_compat (z u v : X) :
    fsBilin z u v = localFSRealForm z ![u,J v] := by
  change (hermitianKernel z u v).re = (localFSForm z ![u,J v]).re
  rw [localFSForm_pair, Complex.ofReal_re, kernel_mulI_right]
  simp [Complex.mul_im]

/-- A native smooth Riemannian metric witnessing compatibility. -/
def localFSSmoothMetric : SmoothRiemannianMetric X X where
  metric := fun z =>
    { bilinear := fsBilin z
      symmetric := by
        intro u v
        change (hermitianKernel z u v).re = (hermitianKernel z v u).re
        rw [← kernel_conj z u v, Complex.conj_re]
      positive := by
        intro u hu
        exact (fsBilin_compat z u u).symm ▸ localFSForm_diag_pos z u hu }
  smooth := by
    intro V
    let v : X → X := fun z => V.atPoint z
    have hproj : ContMDiff (𝓘(ℝ,X).tangent) 𝓘(ℝ,X) ∞
        (fun p : TangentBundle 𝓘(ℝ,X) X => p.2) :=
      contMDiff_snd_tangentBundle_modelSpace X 𝓘(ℝ,X)
    have hvM : ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ v := hproj.comp V.smooth
    have hv : ContDiff ℝ ∞ v := hvM.contDiff
    have hN : ContDiff ℝ ∞ (fun z => ‖v z‖^2) := hv.norm_sq ℂ
    have hI : ContDiff ℝ ∞ (fun z : X => IP(z,v z)) := contDiff_id.inner ℂ hv
    have hNI : ContDiff ℝ ∞ (fun z : X => ‖IP(z,v z)‖^2) := hI.norm_sq ℂ
    have hd : ContDiff ℝ ∞ (den (n := n)) := (contDiff_norm_sq ℂ).add contDiff_const
    have hVal : ContDiff ℝ ∞ (fun z : X => ‖v z‖^2 / den z -
        ‖IP(z,v z)‖^2 / (den z)^2) :=
      (hN.div hd (fun z => (den_pos z).ne')).sub
        (hNI.div (hd.pow 2) (fun z => pow_ne_zero 2 (den_pos z).ne'))
    have hEq : (fun z : X => fsBilin z (v z) (v z)) =
        (fun z : X => ‖v z‖^2 / den z - ‖IP(z,v z)‖^2 / (den z)^2) := by
      funext z
      rw [fsBilin_compat]
      change (localFSForm z ![v z,J (v z)]).re = _
      rw [localFSForm_diagonal, Complex.ofReal_re]
    change ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ (fun z : X => fsBilin z (v z) (v z))
    rw [hEq]
    exact hVal.contMDiff

/-- Full local Kähler conclusion for the actual FS potential, with a
bundled real symplectic form and actual smooth compatible metric. -/
theorem localFSSymplecticForm_isKahler :
    IsKahler (standardChartJ (n := n)) localFSSymplecticForm := by
  refine ⟨standardChartJ_integrable, localFSSmoothMetric, ?_⟩
  exact fun z u v => fsBilin_compat z u v

#print axioms fsBilin_compat
#print axioms localFSSmoothMetric
#print axioms localFSSymplecticForm_isKahler

end CannasHarness.Smooth.Ch16LocalFSKahler
