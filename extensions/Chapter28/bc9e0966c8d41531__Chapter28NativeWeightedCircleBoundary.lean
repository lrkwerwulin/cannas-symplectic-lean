import CannasHarness.Chapter28SurfaceHamiltonianNormal

/-! Genuine native integer-weight Circle action, its actual period-one
fundamental field, and the local normal-form package stated entirely
using actual native pullbacks and native manifold derivatives.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeWeightedCircleBoundary
open CannasHarness.Smooth
open CannasHarness.Chapter28SurfaceHamiltonianNormal
open CannasHarness.Chapter29IntervalGlobalSymplectic
open CannasHarness.Chapter29IntervalResidualAction
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian
local instance : Fact (Module.finrank ℝ ℂ = 1+1) := Complex.finrank_real_complex_fact


local instance : ContMDiffMul 𝓘(ℝ,ℂ) ∞ ℂ := by
  constructor
  rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
  convert! (show ContDiff ℝ ∞ (fun q : ℂ × ℂ ↦ q.1*q.2) from
    contDiff_fst.mul contDiff_snd).contMDiff using 1

def weightedCircleAction (k : ℤ) : SmoothAction CircleModel Circle ℂ ℂ where
  action u z := ((u^k : Circle) : ℂ)*z
  one z := by simp
  mul u v z := by simp [mul_zpow,Circle.coe_mul,mul_assoc]
  smooth := by
    have hc : ContMDiff 𝓘(ℝ,CircleModel) 𝓘(ℝ,ℂ) ∞ (fun u : Circle ↦ ((u^k : Circle) : ℂ)) := by
      cases k with
      | ofNat n => simpa [chartCharacter] using (chartCharacter_contMDiff 0).pow n
      | negSucc n => simpa [chartCharacter,zpow_negSucc] using (chartCharacter_contMDiff 1).pow (n+1)
    exact (hc.comp contMDiff_fst).mul contMDiff_snd

theorem unitPeriodCircle_integer (k : ℤ) (t : ℝ) :
    unitPeriodCircle ((k : ℝ)*t) = unitPeriodCircle t^k := by
  unfold unitPeriodCircle
  rw [← Circle.exp_zsmul]
  congr 1
  simp only [zsmul_eq_mul]
  ring

/-- The curve is the ACTUAL native action orbit of exp(2πit), not an
arbitrarily scaled vector field. -/
theorem weightedCurve_actual_orbit (k : ℤ) (z : ℂ) (t : ℝ) :
    weightedCurve k z t = (weightedCircleAction k).action (unitPeriodCircle t) z := by
  change chartRotation 0 z ((k : ℝ)*t) = _
  simp only [chartRotation,chartCharacter,Fin.isValue,ite_true,unitPeriodCircle_integer]
  rfl

/-- Literal native fundamental-field calibration at the period-one unit
circle generator, for every integer weight and every point. -/
theorem weightedCircle_fundamental (k : ℤ) (z : ℂ) :
    (weightedCircleAction k).fundamental unitPeriodGenerator z = weightedVelocity k z := by
  have ho : ContMDiff 𝓘(ℝ,CircleModel) 𝓘(ℝ,ℂ) ∞ (fun u : Circle ↦ (weightedCircleAction k).action u z) :=
    (weightedCircleAction k).smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hc := mfderiv_comp 0 (ho.mdifferentiableAt (by simp))
    (unitPeriodCircle_contMDiff.mdifferentiableAt (by simp))
  have hf : (fun u : Circle ↦ (weightedCircleAction k).action u z) ∘ unitPeriodCircle = weightedCurve k z := by
    funext t
    exact (weightedCurve_actual_orbit k z t).symm
  rw [hf,unitPeriodCircle_zero,mfderiv_eq_fderiv,(hasFDerivAt_weightedCurve_zero k z).fderiv] at hc
  have hh := congrArg (fun L : ℝ →L[ℝ] ℂ ↦ L (1 : ℝ)) hc
  unfold SmoothAction.fundamental unitPeriodGenerator
  convert! hh.symm using 1
  simp only [smul_apply,Complex.ofRealCLM_apply,Complex.ofReal_one,smul_eq_mul,mul_one]

theorem weightedCircle_action_mfderiv (k : ℤ) (u : Circle) (z : ℂ) :
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ((weightedCircleAction k).action u) z =
      ((u^k : Circle) : ℂ) • ContinuousLinearMap.id ℝ ℂ := by
  rw [mfderiv_eq_fderiv]
  let L : ℂ →L[ℝ] ℂ := ((u^k : Circle) : ℂ) • ContinuousLinearMap.id ℝ ℂ
  change fderiv ℝ L z = L
  exact L.fderiv

/-- Every nonzero integer weight is surjective on the ACTUAL Circle;
this does not assume an abstract divisible-group or covering package. -/
theorem weightedCircle_surjective {k : ℤ} (hk : k ≠ 0) (u : Circle) :
    ∃ v : Circle, v^k = u := by
  let v : Circle := Circle.exp (Complex.arg (u : ℂ)/(k : ℝ))
  refine ⟨v,?_⟩
  rw [← Circle.exp_zsmul]
  simp only [zsmul_eq_mul]
  change Circle.exp ((k : ℝ)*(Complex.arg (u : ℂ)/(k : ℝ))) = u
  rw [mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hk),Circle.exp_arg]

/-- Native local moment normalization for a genuine Hamiltonian integer-
weight Circle action and an arbitrary smooth invariant positive TWO-FORM.
No primitive, equivariant Darboux chart, radial density, flow, or quadratic
Hamiltonian is assumed. This is the general linearized-plane stage;
ordinary C∞ equivariant coordinates on an arbitrary original surface are
still a distinct remaining bridge. -/
theorem exists_native_weightedCircle_boundaryNormal
    (η : ℂ → ℂ [⋀^Fin 2]→L[ℝ] ℝ) (H : ℂ → ℝ) (r : ℝ) (hr : 0 < r)
    (hη : ContDiffOn ℝ ∞ η (ball 0 r)) (hpos : 0 < η 0 ![1,Complex.I])
    (k : ℤ) (hk : k ≠ 0)
    (hInv : ∀ (u : Circle) (z : ℂ), z ∈ ball 0 r →
      Form.pullback ((weightedCircleAction k).action u) η z = η z)
    (hH : ContDiffOn ℝ 1 H (ball 0 r))
    (hHam : ∀ z ∈ ball 0 r, ∀ v : ℂ,
      mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) H z v = η z ![(weightedCircleAction k).fundamental unitPeriodGenerator z,v]) :
    ∃ (δ : ℝ) (_ : 0 < δ) (e : OpenPartialHomeomorph ℂ ℂ),
      e.source = ball 0 δ ∧ e.source ⊆ ball 0 r ∧ e 0 = 0 ∧
      ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ e.symm e.target ∧
      (∀ z ∈ e.source, Form.pullback (E := ℂ) (M := ℂ) e (fun _ ↦ planeAlternating) z = η z) ∧
      (∀ (u : Circle) (z : ℂ), z ∈ e.source →
        (weightedCircleAction k).action u z ∈ e.source ∧
        e ((weightedCircleAction k).action u z) = (weightedCircleAction k).action u (e z)) ∧
      ∀ z ∈ e.source, H z = H 0-Real.pi*(k : ℝ)*‖e z‖^2 := by
  have hNativeInv : ∀ (u : Circle) (z : ℂ), z ∈ ball 0 r →
      (η ((u : ℂ)*z)).compContinuousLinearMap ((u : ℂ) • ContinuousLinearMap.id ℝ ℂ) = η z := by
    intro u z hz
    obtain ⟨v,hv⟩ := weightedCircle_surjective hk u
    have hh := hInv v z hz
    unfold Form.pullback at hh
    rw [weightedCircle_action_mfderiv] at hh
    change (η (((v^k : Circle) : ℂ)*z)).compContinuousLinearMap
      (((v^k : Circle) : ℂ) • ContinuousLinearMap.id ℝ ℂ) = η z at hh
    simpa only [hv] using hh
  have hRaw : ∀ z ∈ ball 0 r, ∀ v : ℂ,
      fderiv ℝ H z v = η z ![weightedVelocity k z,v] := by
    intro z hz v
    have hh := hHam z hz v
    rw [mfderiv_eq_fderiv,weightedCircle_fundamental] at hh
    exact hh
  obtain ⟨δ,hδ,e,hSrc,hSub,h0,hE,hI,hForm,hEquiv,hMoment⟩ :=
    exists_native_circleHamiltonian_normal η H r hr hη hpos hNativeInv k hH hRaw
  refine ⟨δ,hδ,e,hSrc,hSub,h0,hE,hI,hForm,?_,hMoment⟩
  intro u z hz
  exact hEquiv (u^k) z hz


/-- The exact NORMAL FORM just constructed implies a genuinely strict
isolated extremum; this does not replace it with a Hessian-only claim. -/
theorem constructed_normal_strict_extremum (H : ℂ → ℝ) (k : ℤ)
    (e : OpenPartialHomeomorph ℂ ℂ) (he0 : (0 : ℂ) ∈ e.source) (h0 : e 0 = 0)
    (hNormal : ∀ z ∈ e.source, H z = H 0-Real.pi*(k : ℝ)*‖e z‖^2)
    {z : ℂ} (hz : z ∈ e.source) (hnz : z ≠ 0) :
    (0 < k → H z < H 0) ∧ (k < 0 → H 0 < H z) := by
  have hne : e z ≠ 0 := by
    intro he
    exact hnz (e.injOn hz he0 (he.trans h0.symm))
  have hn : 0 < ‖e z‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [hNormal z hz]
  constructor
  · intro hk
    have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hp := mul_pos (mul_pos Real.pi_pos hk') hn
    linarith
  · intro hk
    have hk' : (k : ℝ) < 0 := by exact_mod_cast hk
    have hp := mul_pos (mul_pos Real.pi_pos (neg_pos.mpr hk')) hn
    nlinarith

end CannasHarness.Chapter28NativeWeightedCircleBoundary
