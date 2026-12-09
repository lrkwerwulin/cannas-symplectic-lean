import CannasHarness.CodexAIGCUnnumbered29PhaseForm
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Jacobian angular witnesses for the actual Delzant kernel phase

Differentiate the unit-norm and integer-monomial identities, without
using logarithms or requiring retained complex coordinates to be nonzero.
Then compare ambient two-forms along an actual local moment factorization.
-/
set_option autoImplicit false
noncomputable section

namespace CannasHarness.Delzant
open scoped BigOperators
open Filter Topology

variable {n d : ℕ}

private theorem unitCircleAngular_hasDerivAt (c : ℝ → Circle) (t : ℝ) (w : ℂ)
    (hw : HasDerivAt (fun s ↦ (c s : ℂ)) w t) :
    w = Complex.I * (((c t : ℂ).re * w.im - (c t : ℂ).im * w.re : ℝ) : ℂ) * (c t : ℂ) := by
  let z := (c t : ℂ)
  have hnorm : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    change ‖(c t : ℂ)‖ ^ 2 = 1
    rw [Circle.norm_coe, one_pow]
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hw
  have h := (hr.mul hr).add (hi.mul hi)
  have hconst : (fun s : ℝ ↦ ((c s : ℂ).re * (c s : ℂ).re +
      (c s : ℂ).im * (c s : ℂ).im)) = fun _ ↦ (1 : ℝ) := by
    funext s
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  change HasDerivAt (fun s : ℝ ↦ (c s : ℂ).re * (c s : ℂ).re +
      (c s : ℂ).im * (c s : ℂ).im) _ t at h
  rw [hconst] at h
  have hh := h.unique (hasDerivAt_const t (1 : ℝ))
  change w.re * z.re + z.re * w.re + (w.im * z.im + z.im * w.im) = 0 at hh
  have horth : z.re * w.re + z.im * w.im = 0 := by linarith [hh]
  change w = Complex.I * ((z.re * w.im - z.im * w.re : ℝ) : ℂ) * z
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  · linear_combination -w.re * hnorm + z.re * horth
  · linear_combination -w.im * hnorm + z.im * horth

/-- Along an actual differentiable curve in the Delzant kernel, all phase
derivatives have real angular speeds, and those speeds lie in the real
kernel of the integer normal matrix. No logarithm or angle branch appears. -/
theorem ch29KernelCurve_angularWitness (v : Fin d → Fin n → ℤ)
    (a : ℝ → Fin d → Circle) (t : ℝ) (w : Fin d → ℂ)
    (ha : ∀ i, HasDerivAt (fun s ↦ (a s i : ℂ)) (w i) t)
    (hk : ∀ᶠ s in 𝓝 t, torusProjection v (a s) = 1) :
    ∃ α : Fin d → ℝ,
      (∀ i, w i = Complex.I * (α i : ℂ) * (a t i : ℂ)) ∧
      ∀ j : Fin n, ∑ i : Fin d, (v i j : ℝ) * α i = 0 := by
  classical
  let α : Fin d → ℝ := fun i ↦ (a t i : ℂ).re * (w i).im - (a t i : ℂ).im * (w i).re
  have hw (i : Fin d) : w i = Complex.I * (α i : ℂ) * (a t i : ℂ) :=
    unitCircleAngular_hasDerivAt (fun s ↦ a s i) t (w i) (ha i)
  refine ⟨α,hw,?_⟩
  intro j
  let A : Fin d → ℝ → ℂ := fun i s ↦ (a s i : ℂ) ^ v i j
  have hp (i : Fin d) : HasDerivAt (A i)
      ((v i j : ℂ) * (Complex.I * (α i : ℂ)) * A i t) t := by
    let z := (a t i : ℂ)
    have hz : z ≠ 0 := by
      intro h
      have hh := Circle.norm_coe (a t i)
      change ‖z‖ = 1 at hh
      rw [h, norm_zero] at hh
      exact zero_ne_one hh
    have hR := (hasDerivAt_zpow (v i j) z (Or.inl hz)).hasFDerivAt.restrictScalars ℝ
    have h' := hR.comp_hasDerivAt t (ha i)
    have hA : HasDerivAt (A i) (((v i j : ℂ) * z ^ (v i j - 1)) * w i) t := by
      change HasDerivAt (A i) (w i * ((v i j : ℂ) * z ^ (v i j - 1))) t at h'
      rwa [mul_comm (w i)] at h'
    convert hA using 1
    rw [hw]
    change (v i j : ℂ) * (Complex.I * (α i : ℂ)) * z ^ v i j =
      ((v i j : ℂ) * z ^ (v i j - 1)) * (Complex.I * (α i : ℂ) * z)
    have hz' : z ^ (v i j - 1) * z = z ^ v i j := by
      conv_lhs => arg 2; rw [← zpow_one z]
      rw [← zpow_add₀ hz]
      congr 1
      omega
    rw [← hz']
    ring
  have hprod : HasDerivAt (fun s : ℝ ↦ ∏ i : Fin d, A i s)
      (∑ i : Fin d, (∏ k ∈ Finset.univ.erase i, A k t) *
        ((v i j : ℂ) * (Complex.I * (α i : ℂ)) * A i t)) t := by
    simpa only [smul_eq_mul] using
      (HasDerivAt.fun_finset_prod (u := Finset.univ) (fun i _ ↦ hp i))
  have hker : (fun s : ℝ ↦ ∏ i : Fin d, A i s) =ᶠ[𝓝 t] (fun _ ↦ (1 : ℂ)) := by
    filter_upwards [hk] with s hs
    have hh := congrArg (fun u : Fin n → Circle ↦ (u j : ℂ)) hs
    change Circle.coeHom (∏ i : Fin d, a s i ^ v i j) = Circle.coeHom 1 at hh
    simp only [map_prod, map_zpow, map_one] at hh
    exact hh
  have hOne : (∏ i : Fin d, A i t) = 1 := hker.self_of_nhds
  have hzero := (hprod.congr_of_eventuallyEq hker.symm).unique (hasDerivAt_const t (1 : ℂ))
  have hterm (i : Fin d) :
      (∏ k ∈ Finset.univ.erase i, A k t) *
        ((v i j : ℂ) * (Complex.I * (α i : ℂ)) * A i t) =
          (v i j : ℂ) * (Complex.I * (α i : ℂ)) := by
    calc
      _ = (v i j : ℂ) * (Complex.I * (α i : ℂ)) *
          ((∏ k ∈ Finset.univ.erase i, A k t) * A i t) := by ring
      _ = _ := by rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i), hOne, mul_one]
  simp only [hterm] at hzero
  have hi := congrArg Complex.im hzero
  simpa [Complex.im_sum, Complex.mul_re, Complex.mul_im, mul_assoc] using hi

/-- Directional Jacobian of the actual variable diagonal phase action. For
each direction its angular correction is a real kernel vector. -/
theorem ch29KernelPhase_fderiv_angularWitness {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (v : Fin d → Fin n → ℤ) (a : P → Fin d → Circle) (f : P → (Fin d → ℂ)) (p u : P)
    (ha : ∀ i, DifferentiableAt ℝ (fun q ↦ (a q i : ℂ)) p)
    (hf : DifferentiableAt ℝ f p)
    (hk : ∀ᶠ q in 𝓝 p, torusProjection v (a q) = 1) :
    ∃ α : Fin d → ℝ,
      (∀ j : Fin n, ∑ i : Fin d, (v i j : ℝ) * α i = 0) ∧
      fderiv ℝ (fun q ↦ diagonalAction (a q) (f q)) p u =
        ch29PhaseVelocity (a p) (f p) (fderiv ℝ f p u) α := by
  let line : ℝ → P := fun t ↦ p + t • u
  have hline : HasDerivAt line u (0 : ℝ) := by
    have H := (hasDerivAt_const (0 : ℝ) p).add ((hasDerivAt_id (0 : ℝ)).smul_const u)
    simp only [one_smul, zero_add] at H
    exact H
  have hline0 : line 0 = p := by simp [line]
  let w : Fin d → ℂ := fun i ↦ fderiv ℝ (fun q ↦ (a q i : ℂ)) p u
  have hA (i : Fin d) : HasDerivAt (fun t ↦ (a (line t) i : ℂ)) (w i) 0 := by
    have hh := (ha i).hasFDerivAt
    rw [← hline0] at hh
    have H := hh.comp_hasDerivAt 0 hline
    rwa [hline0] at H
  have hk' : ∀ᶠ t in 𝓝 (0 : ℝ), torusProjection v (a (line t)) = 1 := by
    have hT := hline.continuousAt
    change Tendsto line (𝓝 0) (𝓝 (line 0)) at hT
    rw [hline0] at hT
    exact hT hk
  obtain ⟨α,hα,hαv⟩ := ch29KernelCurve_angularWitness v (a ∘ line) 0 w hA hk'
  refine ⟨α,hαv,?_⟩
  let g : P → (Fin d → ℂ) := fun q ↦ diagonalAction (a q) (f q)
  have hd (i : Fin d) : DifferentiableAt ℝ (fun q ↦ f q i) p :=
    differentiableAt_pi.mp hf i
  have hg (i : Fin d) : DifferentiableAt ℝ (fun q ↦ g q i) p := (ha i).mul (hd i)
  have hG : DifferentiableAt ℝ g p := differentiableAt_pi.mpr hg
  funext i
  have hg' := congrArg (fun L : P →L[ℝ] ℂ ↦ L u) (fderiv_apply hG i)
  have hf' := congrArg (fun L : P →L[ℝ] ℂ ↦ L u) (fderiv_apply hf i)
  change fderiv ℝ g p u i = _
  rw [← show fderiv ℝ (fun q ↦ g q i) p u = fderiv ℝ g p u i from hg']
  change fderiv ℝ (fun q ↦ (a q i : ℂ) * f q i) p u = _
  have hm := congrArg (fun L : P →L[ℝ] ℂ ↦ L u)
    (((ha i).hasFDerivAt.mul (hd i).hasFDerivAt).fderiv)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at hm
  change fderiv ℝ (fun q ↦ (a q i : ℂ) * f q i) p u =
    (a p i : ℂ) * (fderiv ℝ (fun q ↦ f q i) p u) + f p i * w i at hm
  rw [hm, show fderiv ℝ (fun q ↦ f q i) p u = fderiv ℝ f p u i from hf', hα i]
  simp only [Function.comp_apply, hline0, ch29PhaseVelocity]
  ring

/-- The actual dual projection of the integral normal matrix, as a real
continuous linear map. -/
def ch29DualProjectionCLM (v : Fin d → Fin n → ℤ) :
    (Fin n → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ j : Fin n, (v i j : ℝ) • (ContinuousLinearMap.proj j)

theorem ch29DualProjectionCLM_apply (v : Fin d → Fin n → ℤ) (x : Fin n → ℝ) :
    ch29DualProjectionCLM v x = dualProjection v x := by
  funext i
  simp [ch29DualProjectionCLM, dualProjection, smul_eq_mul, mul_comm]

/-- Differentiating the actual local moment factorization supplies all
level-tangent witnesses needed by the phase-form comparison. -/
theorem ch29AmbientMomentTangent_of_factorization {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (f : P → (Fin d → ℂ)) (x : P → (Fin n → ℝ)) (p u : P)
    (hf : DifferentiableAt ℝ f p) (hx : DifferentiableAt ℝ x p)
    (h : ambientMoment bounds ∘ f =ᶠ[𝓝 p] dualProjection v ∘ x) :
    fderiv ℝ (ambientMoment bounds) (f p) (fderiv ℝ f p u) =
      dualProjection v (fderiv ℝ x p u) := by
  have hm : DifferentiableAt ℝ (ambientMoment bounds) (f p) := by
    apply differentiableAt_pi.mpr
    intro i
    have hr : DifferentiableAt ℝ (fun z : Fin d → ℂ ↦ (z i).re) (f p) :=
      Complex.reCLM.differentiableAt.comp _ (ContinuousLinearMap.proj (R := ℝ) i : (Fin d → ℂ) →L[ℝ] ℂ).differentiableAt
    have hi : DifferentiableAt ℝ (fun z : Fin d → ℂ ↦ (z i).im) (f p) :=
      Complex.imCLM.differentiableAt.comp _ (ContinuousLinearMap.proj (R := ℝ) i : (Fin d → ℂ) →L[ℝ] ℂ).differentiableAt
    unfold ambientMoment
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    exact (differentiableAt_const (bounds i)).sub
      ((differentiableAt_const Real.pi).mul ((hr.mul hr).add (hi.mul hi)))
  let L := ch29DualProjectionCLM v
  have h' : ambientMoment bounds ∘ f =ᶠ[𝓝 p] L ∘ x := by
    filter_upwards [h] with q hq
    simpa only [Function.comp_apply, L, ch29DualProjectionCLM_apply] using hq
  have hl := L.hasFDerivAt.comp p hx.hasFDerivAt
  have hchain := fderiv_comp p hm hf
  have he := hchain.symm.trans (h'.fderiv_eq.trans hl.fderiv)
  have hu := congrArg (fun A : P →L[ℝ] (Fin d → ℝ) ↦ A u) he
  change fderiv ℝ (ambientMoment bounds) (f p) (fderiv ℝ f p u) =
    ch29DualProjectionCLM v (fderiv ℝ x p u) at hu
  rw [ch29DualProjectionCLM_apply] at hu
  exact hu

/-- The ambient two-form pullback is invariant under a genuine varying
kernel phase on a locally moment-factorized parametrized level patch. -/
theorem ch29KernelPhase_stdForm_pullback_of_factorization {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (a : P → Fin d → Circle) (f : P → (Fin d → ℂ)) (x : P → (Fin n → ℝ)) (p : P)
    (ha : ∀ i, DifferentiableAt ℝ (fun q ↦ (a q i : ℂ)) p)
    (hf : DifferentiableAt ℝ f p) (hx : DifferentiableAt ℝ x p)
    (hk : ∀ᶠ q in 𝓝 p, torusProjection v (a q) = 1)
    (hm : ambientMoment bounds ∘ f =ᶠ[𝓝 p] dualProjection v ∘ x) :
    let g := fun q ↦ diagonalAction (a q) (f q)
    (CannasHarness.Smooth.delzantCoordinateStdForm (Fin d)).compContinuousLinearMap
      (fderiv ℝ g p) =
      (CannasHarness.Smooth.delzantCoordinateStdForm (Fin d)).compContinuousLinearMap
        (fderiv ℝ f p) := by
  apply ch29VariablePhase_fderiv_pullback_eq v bounds (a p)
  intro u
  obtain ⟨α, hv, hd⟩ := ch29KernelPhase_fderiv_angularWitness v a f p u ha hf hk
  exact ⟨α, fderiv ℝ x p u, hv,
    ch29AmbientMomentTangent_of_factorization v bounds f x p u hf hx hm, hd⟩

#print axioms ch29KernelCurve_angularWitness
#print axioms ch29KernelPhase_fderiv_angularWitness
#print axioms ch29AmbientMomentTangent_of_factorization
#print axioms ch29KernelPhase_stdForm_pullback_of_factorization
end CannasHarness.Delzant
