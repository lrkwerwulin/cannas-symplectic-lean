import CannasHarness.Chapter28ActualBookFiniteMixedPolarTensor
import CannasHarness.Chapter28ActualStockPeriodExponentialJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module BigOperators
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualBookFreeCoframe
open CannasHarness.Chapter28ActualBookFiniteMixedPolarTensor
open CannasHarness.Chapter28ActualBookStockPolarSignedJet
open CannasHarness.Chapter28ActualBookPolarSymplecticPullback
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates

variable {J : Type} [Fintype J]
local notation "L" => (J→Circle)
local notation "D" => (CircleProductModel J)
local notation "V" => (J→ℝ)
local notation "Iᴸ" => 𝓘(ℝ,D)
local notation "Iᵛ" => 𝓘(ℝ,V)
local notation "Iʳ" => 𝓘(ℝ,ℝ)
local notation "Iᶜ" => 𝓘(ℝ,ℂ)
local notation "E₁" => (EuclideanSpace ℝ (Fin 1))
local instance stockAtlas : ChartedSpace D L := standardCircleProductChartedSpace J
local instance stockLie : LieGroup Iᴸ ∞ L := standardCircleProductLieGroup J

def actualStockFreeLeftJet (g : L) : D→L[ℝ]D :=
  mfderiv Iᴸ Iᴸ (fun a : L↦g*a) (1:L)

/-- Native left translation of an original period-one tangent
produces the true angular coordinate used by the book's polar
pullback at EVERY original circle phase. -/
theorem actualBookFreeAngle_of_leftPeriodJet (g : L) (v : V) (j : J) :
    bookStockCircleAngleJet (g j)
      ((mfderiv Iᴸ (𝓡 1) (fun a : L↦a j) g : D→L[ℝ]E₁)
        (actualStockFreeLeftJet g (actualStockPeriodExponentialJet v)))=v j := by
  letI := finrank_real_complex_fact'
  let l : ℝ→V := fun s↦s•v
  let q : L→L := fun a↦g*a
  let p : L→Circle := fun a↦a j
  let f : ℝ→L := q ∘ actualStockPeriodExp ∘ l
  let a := actualStockFreeLeftJet g (actualStockPeriodExponentialJet v)
  have hl : HasMFDerivAt Iʳ Iᵛ l 0 (ContinuousLinearMap.toSpanSingleton ℝ v) := by
    simpa only [one_smul,id_eq] using (((hasDerivAt_id (0:ℝ)).smul_const v).hasFDerivAt).hasMFDerivAt
  have hl0 : l 0=0 := zero_smul _ _
  have he0 : actualStockPeriodExp (l 0)=(1:L) := (congrArg _ hl0).trans actualStockPeriodExp_zero
  have he : HasMFDerivAt Iᵛ Iᴸ actualStockPeriodExp (l 0) actualStockPeriodExponentialJet :=
    hl0.symm ▸ ((actualStockPeriodExp_native_smooth (K:=J)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hq : ContMDiff Iᴸ Iᴸ ∞ q := contMDiff_const.mul contMDiff_id
  have hq' : HasMFDerivAt Iᴸ Iᴸ q (actualStockPeriodExp (l 0)) (actualStockFreeLeftJet g) :=
    he0.symm ▸ (hq.mdifferentiableAt (by simp)).hasMFDerivAt
  have hc : ((actualStockFreeLeftJet g).comp (actualStockPeriodExponentialJet (K:=J))).comp
      (ContinuousLinearMap.toSpanSingleton ℝ v)=ContinuousLinearMap.toSpanSingleton ℝ a := by
    apply ContinuousLinearMap.ext
    intro r
    change actualStockFreeLeftJet g (actualStockPeriodExponentialJet (r•v))=r•a
    simp only [map_smul,a]
  have hf : HasMFDerivAt Iʳ Iᴸ f 0 (ContinuousLinearMap.toSpanSingleton ℝ a) := by
    have h := (hq'.comp (l 0) he).comp (0:ℝ) hl
    exact hc ▸ h
  have hf0 : f 0=g := (congrArg q he0).trans (mul_one g)
  let P : D→L[ℝ]E₁ := mfderiv Iᴸ (𝓡 1) p g
  have hP : HasMFDerivAt Iᴸ (𝓡 1) p (f 0) P :=
    hf0.symm ▸ ((standardCircleProduct_eval_contMDiff J j).mdifferentiableAt (by simp)).hasMFDerivAt
  let Q := bookStockCircleAmbientJet (g j)
  have hQ : HasMFDerivAt (𝓡 1) Iᶜ (fun s : Circle↦(s:ℂ)) (p (f 0)) Q := by
    rw [hf0]
    exact ((contMDiff_coe_sphere (m:=∞) (n:=1) (g j)).mdifferentiableAt (by simp)).hasMFDerivAt
  let F : ℝ→ℂ := fun s↦(g j:ℂ)*Complex.exp (((2*Real.pi*(s*v j):ℝ):ℂ)*Complex.I)
  have hF₁ : HasDerivAt F (Q (P a)) 0 := by
    have h := ((hQ.comp (f 0) hP).comp (0:ℝ) hf).hasFDerivAt.hasDerivAt
    change HasDerivAt F (Q (P ((1:ℝ)•a))) 0 at h
    simpa only [one_smul] using h
  have hD : HasDerivAt (fun s : ℝ↦2*Real.pi*(s*v j)) (2*Real.pi*v j) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).mul_const (v j)).const_mul (2*Real.pi))
  have hF₂ : HasDerivAt F ((g j:ℂ)*(((2*Real.pi*v j:ℝ):ℂ)*Complex.I)) 0 := by
    simpa [F] using (((hD.ofReal_comp.mul_const Complex.I).cexp).const_mul (g j:ℂ))
  have hJet := hF₁.unique hF₂
  change (2*Real.pi)⁻¹*complexCoordinateArea (g j:ℂ) (Q (P a))=_
  rw [hJet]
  have hArea := complexCoordinateArea_rotate (g j:ℂ) (1:ℂ) (((2*Real.pi*v j:ℝ):ℂ)*Complex.I)
    (Circle.norm_coe (g j))
  rw [mul_one] at hArea
  rw [hArea]
  have hconst : (2*Real.pi)≠0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  simp only [complexCoordinateArea,Complex.one_re,Complex.one_im,Complex.mul_im,
    Complex.ofReal_re,Complex.I_im,Complex.ofReal_im,Complex.I_re,mul_one,mul_zero,
    zero_mul,add_zero,sub_zero,←mul_assoc,inv_mul_cancel₀ hconst,one_mul]

variable {I : Type} [Fintype I]
local notation "S" => (StockMixedCell I J)
local notation "P" => ((J→ℝ)×(I→ℂ))
local notation "W" => (D×P)
local notation "Iˢ" => (Iᴸ.prod 𝓘(ℝ,P))
local notation "Iᵖ" => ((𝓡 1).prod Iʳ)

/-- The book's literal native polar pair differential has exactly
the original stock projection in its first coordinate. -/
theorem actualBookMixedPairJet_angle (j : J) (x : S) (u : W) :
    (bookMixedPolarPairJet j x u).1=
      (mfderiv Iᴸ (𝓡 1) (fun a : L↦a j) x.1 : D→L[ℝ]E₁) u.1 := by
  let k : P→L[ℝ]ℝ := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J↦ℝ) j).comp
    (ContinuousLinearMap.fst ℝ (J→ℝ) (I→ℂ))
  have hp : ContMDiff Iˢ Iᵖ ∞ (bookMixedPolarPair (I:=I) j) :=
    ((standardCircleProduct_eval_contMDiff J j).comp contMDiff_fst).prodMk
      (k.contDiff.contMDiff.comp contMDiff_snd)
  have hF : HasMFDerivAt Iᵖ (𝓡 1) (Prod.fst : Circle×ℝ→Circle) (bookMixedPolarPair j x)
      (ContinuousLinearMap.fst ℝ E₁ ℝ) :=
    hasMFDerivAt_fst (I:=(𝓡 1)) (I':=Iʳ) (x:=bookMixedPolarPair j x)
  let A : D→L[ℝ]E₁ := mfderiv Iᴸ (𝓡 1) (fun a : L↦a j) x.1
  have hA : HasMFDerivAt Iᴸ (𝓡 1) (fun a : L↦a j) x.1 A :=
    ((standardCircleProduct_eval_contMDiff J j).mdifferentiableAt (by simp)).hasMFDerivAt
  have hDP : HasMFDerivAt Iˢ Iᴸ (Prod.fst : S→L) x (ContinuousLinearMap.fst ℝ D P) :=
    hasMFDerivAt_fst (I:=Iᴸ) (I':=𝓘(ℝ,P)) (x:=x)
  have hx : (Prod.fst : Circle×ℝ→Circle) ∘ bookMixedPolarPair (I:=I) j=
      (fun a : L↦a j) ∘ (Prod.fst : S→L) := rfl
  have h := (hF.comp x (hp.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [hx,(hA.comp x hDP).mfderiv] at h
  exact (congrArg (fun X : W→L[ℝ]E₁↦X u) h).symm

end CannasHarness.Chapter28ActualBookFreeCoframe
