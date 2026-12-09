import CannasHarness.CodexAIGCUnnumbered29ResidualChart
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Infinitesimal residual action and the Hamiltonian identity in a vertex chart. -/
set_option autoImplicit false
noncomputable section
open Set CannasHarness.Smooth
open scoped BigOperators
namespace CannasHarness.Delzant
variable {n d : ℕ}

/-- Real coefficients in the selected normal basis, using the same matrix
as the actual residual monomial formula. -/
def ch29ResidualRealCoefficients (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
  ch28RealProjection (fun j ↦ b.equivFun (Pi.basisFun ℤ (Fin n) j))

private theorem ch29ResidualRealCoefficients_spec (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (ξ : Fin n → ℝ) : ch28RealProjection b (ch29ResidualRealCoefficients b ξ) = ξ := by
  let s := b.equivFun.toLinearMap
  have hZ : (ch28LatticeProjection b).comp s = LinearMap.id := by
    apply LinearMap.ext
    intro x
    change (∑ i, b.equivFun x i • b i) = x
    exact b.sum_repr x
  have hR := ch28RealProjection_comp_section b s hZ
  have hcols : ch29ResidualRealCoefficients b = ch28RealSection s := by
    apply (Pi.basisFun ℝ (Fin n)).ext
    intro j
    unfold ch29ResidualRealCoefficients
    rw [ch28ColumnMap_basisFun, ch28RealSection, Module.Basis.constr_basis]
    rfl
  rw [hcols]
  exact LinearMap.congr_fun hR ξ

/-- The generator uses the period-one convention for the actual circle. -/
def ch29ResidualGenerator (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (ξ : Fin n → ℝ) (w : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ ((2 * Real.pi * ch29ResidualRealCoefficients b ξ i : ℝ) : ℂ) * Complex.I * w i

/-- Exact derivative of the actual residual monomial action in a vertex chart. -/
theorem ch29ResidualMonomial_hasDerivAt (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (ξ : Fin n → ℝ) (w : Fin n → ℂ) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦
      (ch29ResidualChartCharacter b (ch28TorusLift (t • ξ)) i : ℂ) * w i)
      (ch29ResidualGenerator b ξ w i) 0 := by
  let k : ℂ := ((2 * Real.pi * ch29ResidualRealCoefficients b ξ i : ℝ) : ℂ) * Complex.I
  have he : (fun t : ℝ ↦ (ch29ResidualChartCharacter b (ch28TorusLift (t • ξ)) i : ℂ) * w i) =
      fun t : ℝ ↦ Complex.exp ((t : ℂ) * k) * w i := by
    funext t
    unfold ch29ResidualChartCharacter
    rw [ch28TorusProjection_lift, map_smul]
    congr 1
    change (Circle.exp (2 * Real.pi * (t • ch29ResidualRealCoefficients b ξ) i) : ℂ) = _
    rw [Circle.coe_exp]
    congr 1
    simp [Pi.smul_apply, smul_eq_mul, k]
    ring
  rw [he]
  have hreal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := by
    change HasDerivAt (⇑Complex.ofRealCLM) (Complex.ofRealCLM 1) (0 : ℝ)
    exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt
  have h := ((hreal.mul_const k).cexp.mul_const (w i))
  simpa [k, ch29ResidualGenerator] using h

private theorem ch29Pair_selected (v : Fin d → Fin n → ℤ) (face : Fin n ↪ Fin d)
    (b : Module.Basis (Fin n) ℤ (Fin n → ℤ)) (hb : ∀ i, v (face i) = b i)
    (x ξ : Fin n → ℝ) :
    (∑ i, x i * ξ i) = ∑ i, ch29ResidualRealCoefficients b ξ i * dualProjection v x (face i) := by
  conv_lhs => rw [← ch29ResidualRealCoefficients_spec b ξ]
  change (∑ i, x i * (∑ j, ch29ResidualRealCoefficients b ξ j • ch28CastVector (b j)) i) = _
  simp only [Finset.sum_apply, Pi.smul_apply, ch28CastVector, smul_eq_mul, dualProjection, hb,
    Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- With the convention λ−π‖w‖², the derivative of the moment pairing
equals ω(generator, direction) in literal standard retained coordinates. -/
theorem ch29LocalHamiltonian_hasDerivAt (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (face : Fin n ↪ Fin d) (b : Module.Basis (Fin n) ℤ (Fin n → ℤ))
    (hb : ∀ i, v (face i) = b i) (ξ : Fin n → ℝ) (w u : Fin n → ℂ) :
    HasDerivAt (fun t : ℝ ↦ ∑ i,
      ch29SliceMomentPoint v bounds face b hb (w + t • u) i * ξ i)
      (delzantCoordinateStdForm (Fin n) ![ch29ResidualGenerator b ξ w,u]) 0 := by
  let c := ch29ResidualRealCoefficients b ξ
  have he : (fun t : ℝ ↦ ∑ i,
      ch29SliceMomentPoint v bounds face b hb (w + t • u) i * ξ i) =
      fun t : ℝ ↦ ∑ i, c i * (bounds (face i) - Real.pi *
        (((w i).re + t * (u i).re)^2 + ((w i).im + t * (u i).im)^2)) := by
    funext t
    rw [ch29Pair_selected v face b hb]
    apply Finset.sum_congr rfl
    intro i _
    rw [ch29SliceMomentPoint_spec, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero, pow_two, c]
  have h (i : Fin n) :
      HasDerivAt (fun t : ℝ ↦ c i * (bounds (face i) - Real.pi *
        (((w i).re + t * (u i).re)^2 + ((w i).im + t * (u i).im)^2)))
      (c i * (0 - Real.pi * (2 * (w i).re * (u i).re + 2 * (w i).im * (u i).im))) 0 := by
    have hr := (hasDerivAt_const (0 : ℝ) (w i).re).add ((hasDerivAt_id (0 : ℝ)).mul_const (u i).re)
    have hi := (hasDerivAt_const (0 : ℝ) (w i).im).add ((hasDerivAt_id (0 : ℝ)).mul_const (u i).im)
    have hsum := (hr.pow 2).add (hi.pow 2)
    have hh := ((hasDerivAt_const (0 : ℝ) (bounds (face i))).sub (hsum.const_mul Real.pi)).const_mul (c i)
    simpa [id, pow_one] using hh
  rw [he, delzantCoordinateStdForm_apply]
  apply (HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) ↦ h i)).congr_deriv
  apply Finset.sum_congr rfl
  intro i _
  simp [ch29ResidualGenerator, c, Complex.mul_re, Complex.mul_im]
  ring

end CannasHarness.Delzant
#print axioms CannasHarness.Delzant.ch29ResidualMonomial_hasDerivAt
#print axioms CannasHarness.Delzant.ch29LocalHamiltonian_hasDerivAt
