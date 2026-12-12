import CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph
import CannasHarness.Chapter28ActualBookPolarSymplecticPullback
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 19000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold ComplexConjugate
namespace CannasHarness.Chapter28ActualBookStockPolarSignedJet
open CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph
open CannasHarness.Chapter28ActualBookPolarSymplecticPullback

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "Eᴾ" => (E₁×ℝ)
local notation "Iᶜ" => 𝓘(ℝ,ℂ)
local notation "Iᴾ" => (𝓡 1).prod 𝓘(ℝ,ℝ)
local notation "Iᴿ" => 𝓘(ℝ,ℝ)

def bookStockCircleAmbientJet (t : Circle) : E₁→L[ℝ]ℂ :=
  mfderiv (𝓡 1) Iᶜ (fun z : Circle ↦ (z:ℂ)) t

/-- Signed angular coefficient in period-one units, using only the
literal ambient differential of the stock circle inclusion. -/
def bookStockCircleAngleJet (t : Circle) (u : E₁) : ℝ :=
  (2*Real.pi)⁻¹*complexCoordinateArea (t:ℂ) (bookStockCircleAmbientJet t u)

theorem bookStockCircleAmbientJet_orthogonal (t : Circle) (u : E₁) :
    (t:ℂ).re*(bookStockCircleAmbientJet t u).re +
      (t:ℂ).im*(bookStockCircleAmbientJet t u).im=0 := by
  letI := finrank_real_complex_fact'
  have hu : bookStockCircleAmbientJet t u∈(ℝ ∙ (t:ℂ))ᗮ := by
    rw [←range_mfderiv_coe_sphere (n:=1) t]
    exact ⟨u,rfl⟩
  have h := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hu
  rw [Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im] at h
  linarith [h]

theorem bookStockCircleAmbientJet_rotate (t : Circle) (u : E₁) :
    bookStockCircleAmbientJet t u=(t:ℂ)*
      ((complexCoordinateArea (t:ℂ) (bookStockCircleAmbientJet t u):ℂ)*Complex.I) := by
  let a : ℂ := (t:ℂ)
  let v := bookStockCircleAmbientJet t u
  have hN : a.re*a.re+a.im*a.im=1 := by
    rw [←Complex.normSq_apply,Complex.normSq_eq_norm_sq]
    change ‖(t:ℂ)‖^2=1
    rw [Circle.norm_coe,one_pow]
  have hO : a.re*v.re+a.im*v.im=0 := bookStockCircleAmbientJet_orthogonal t u
  change v=a*((complexCoordinateArea a v:ℂ)*Complex.I)
  apply Complex.ext
  · simp [complexCoordinateArea,Complex.mul_re]
    linear_combination a.re*hO-v.re*hN
  · simp [complexCoordinateArea,Complex.mul_im]
    linear_combination a.im*hO-v.im*hN

theorem bookPolarFreeRadius_hasDerivAt (b p : ℝ) (hp : p<b) :
    HasDerivAt (bookPolarFreeRadius b) (-(bookPolarFreeRadius b p)⁻¹) p := by
  have h₀ : HasDerivAt (fun q : ℝ ↦ 2*(b-q)) (-2) p := by
    simpa using (hasDerivAt_const p b |>.sub (hasDerivAt_id p)).const_mul (2:ℝ)
  have hpos : 0<2*(b-p) := by linarith
  have h := h₀.sqrt hpos.ne'
  have hz : Real.sqrt (2*(b-p)) ≠0 := (Real.sqrt_pos.mpr hpos).ne'
  have he : -(bookPolarFreeRadius b p)⁻¹=-2/(2*Real.sqrt (2*(b-p))) := by
    change -(Real.sqrt (2*(b-p)))⁻¹=_
    field_simp [hz]
  rw [he]
  exact h

/-- On the entire original open p<b, this total function is exactly
the coe of the native polar inverse. -/
def actualBookStockPolarInverse (b : ℝ) (x : Circle×ℝ) : ℂ :=
  (x.1:ℂ)*(bookPolarFreeRadius b x.2:ℂ)

theorem actualBookStockPolarInverse_mfderiv (b : ℝ) (x : Circle×ℝ) (hx : x.2<b) (u : Eᴾ) :
    (mfderiv Iᴾ Iᶜ (actualBookStockPolarInverse b) x : Eᴾ→L[ℝ]ℂ) u =
      (bookPolarFreeRadius b x.2:ℂ)*bookStockCircleAmbientJet x.1 u.1 +
      (x.1:ℂ)*((-(bookPolarFreeRadius b x.2)⁻¹*u.2:ℝ):ℂ) := by
  letI := finrank_real_complex_fact'
  let jt := bookStockCircleAmbientJet x.1
  let jR : ℝ→L[ℝ]ℝ := (1:ℝ→L[ℝ]ℝ).smulRight (-(bookPolarFreeRadius b x.2)⁻¹)
  have ht : HasMFDerivAt (𝓡 1) Iᶜ (fun t : Circle ↦ (t:ℂ)) x.1 jt :=
    ((contMDiff_coe_sphere (m:=∞) (n:=1) x.1).mdifferentiableAt (by simp)).hasMFDerivAt
  have hr : HasMFDerivAt Iᴿ Iᴿ (bookPolarFreeRadius b) x.2 jR :=
    (bookPolarFreeRadius_hasDerivAt b x.2 hx).hasFDerivAt.hasMFDerivAt
  have h₀ := ht.comp x (hasMFDerivAt_fst (I:=(𝓡 1)) (I':=Iᴿ) (x:=x))
  have h₁ := hr.comp x (hasMFDerivAt_snd (I:=(𝓡 1)) (I':=Iᴿ) (x:=x))
  let x₀ : ℝ × ℂ := (bookPolarFreeRadius b x.2,(x.1:ℂ))
  have hSmul := (hasFDerivAt_fst (𝕜:=ℝ) (E:=ℝ) (F:=ℂ) (p:=x₀)).smul
    (hasFDerivAt_snd (𝕜:=ℝ) (E:=ℝ) (F:=ℂ) (p:=x₀))
  have hDS := hSmul.hasMFDerivAt
  rw [modelWithCornersSelf_prod, ←chartedSpaceSelf_prod] at hDS
  have h := hDS.comp x (h₁.prodMk h₀)
  have e := congrArg (fun L : Eᴾ→L[ℝ]ℂ ↦ L u) h.mfderiv
  have hF : (((Prod.fst : ℝ × ℂ → ℝ) • (Prod.snd : ℝ × ℂ → ℂ)) ∘
      fun p : Circle × ℝ ↦ ((bookPolarFreeRadius b ∘ Prod.snd) p,
        ((fun t : Circle ↦ (t:ℂ)) ∘ Prod.fst) p)) =
      actualBookStockPolarInverse b := by
    funext p
    change bookPolarFreeRadius b p.2 • (p.1:ℂ)=(p.1:ℂ)*(bookPolarFreeRadius b p.2:ℂ)
    rw [Complex.real_smul,mul_comm]
  rw [hF] at e
  change (mfderiv Iᴾ Iᶜ (actualBookStockPolarInverse b) x : Eᴾ→L[ℝ]ℂ) u =
    (bookPolarFreeRadius b x.2) • (jt u.1) + (jR u.2) • (x.1:ℂ) at e
  have hj : jR u.2=-(bookPolarFreeRadius b x.2)⁻¹*u.2 := by
    change u.2 * (-(bookPolarFreeRadius b x.2)⁻¹) = _
    exact mul_comm _ _
  rw [e,hj,Complex.real_smul,Complex.real_smul]
  simp only [jt,mul_comm (x.1:ℂ)]


/-- Actual signed tensor comparison on the complete nonzero free
factor. Book form is (dx∧dy)/(2π), momentum is b−|z|²/2, and the
angle is the true intrinsic stock period-one circle. -/
theorem actualBookStockPolarInverse_signed_pullback (b : ℝ) (x : Circle×ℝ)
    (hx : x.2<b) (u v : Eᴾ) :
    (2*Real.pi)⁻¹*complexCoordinateArea
      (mfderiv Iᴾ Iᶜ (actualBookStockPolarInverse b) x u)
      (mfderiv Iᴾ Iᶜ (actualBookStockPolarInverse b) x v) =
      bookStockCircleAngleJet x.1 u.1*v.2-u.2*bookStockCircleAngleJet x.1 v.1 := by
  let R := bookPolarFreeRadius b x.2
  let a : ℂ := (x.1:ℂ)
  let θ (w : E₁) := complexCoordinateArea a (bookStockCircleAmbientJet x.1 w)
  have hz : R≠0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hD (w : Eᴾ) : (mfderiv Iᴾ Iᶜ (actualBookStockPolarInverse b) x : Eᴾ→L[ℝ]ℂ) w =
      a*((R:ℂ)*((θ w.1:ℂ)*Complex.I)+((-R⁻¹*w.2:ℝ):ℂ)) := by
    rw [actualBookStockPolarInverse_mfderiv b x hx,bookStockCircleAmbientJet_rotate]
    change (R:ℂ)*(a*((θ w.1:ℂ)*Complex.I))+a*((-R⁻¹*w.2:ℝ):ℂ)=_
    ring
  rw [hD u,hD v,complexCoordinateArea_rotate _ _ _ (Circle.norm_coe x.1)]
  change _ = (2*Real.pi)⁻¹*θ u.1*v.2-u.2*((2*Real.pi)⁻¹*θ v.1)
  unfold complexCoordinateArea
  simp [Complex.mul_re,Complex.mul_im]
  field_simp [hz,Real.pi_ne_zero]; ring

end CannasHarness.Chapter28ActualBookStockPolarSignedJet
