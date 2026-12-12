import CannasHarness.Chapter28ActualBookFiniteMixedPolar
import CannasHarness.Chapter28ActualBookStockPolarSignedJet
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter28ActualBookFiniteMixedPolarTensor
open CannasHarness.Chapter28ActualStockBookScalarPolarDiffeomorph
open CannasHarness.Chapter28ActualBookStockPolarSignedJet
open CannasHarness.Chapter28ActualBookPolarSymplecticPullback
open CannasHarness.Chapter28ActualBookFiniteMixedPolar
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I J : Type} [Fintype I] [Fintype J]
local notation "C₀" => ((I⊕J)→ℂ)
local notation "S₀" => (StockMixedCell I J)
local notation "P₀" => ((J→ℝ)×(I→ℂ))
local notation "V₀" => (CircleProductModel J×P₀)
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "Iᶜ" => 𝓘(ℝ,C₀)
local notation "Iᶜ₁" => 𝓘(ℝ,ℂ)
local notation "Iᵀ" => 𝓘(ℝ,CircleProductModel J)
local notation "Iˢ" => (Iᵀ.prod 𝓘(ℝ,P₀))
local notation "Iᴾ" => ((𝓡 1).prod 𝓘(ℝ,ℝ))
local instance productCircleAtlas : ChartedSpace (CircleProductModel J) (J→Circle) :=
  standardCircleProductChartedSpace J

private theorem bookMixedPolarWrite_total_contMDiffAt (b : J→ℝ) (x : S₀)
    (hx : ∀j,x.2.1 j<b j) : ContMDiffAt Iˢ Iᶜ ∞ (actualBookMixedPolarWrite b) x := by
  let p : bookMixedPolarFreeDomain (I:=I) b := ⟨x,hx⟩
  have hV : ContMDiff Iᶜ Iᶜ ∞ (Subtype.val : bookMixedPolarComplexDomain (I:=I) (J:=J) → C₀) :=
    contMDiff_subtype_val
  have hF := (hV.comp (bookMixedPolarWrite_smooth (I:=I) b)).contMDiffAt (x:=p)
  exact (contMDiffAt_subtype_iff (x:=p) (f:=actualBookMixedPolarWrite b)).mp hF

omit [Fintype I] [Fintype J] in
/-- Original native angle/real-momentum coordinate extraction, on the
same stock product manifold as the collapse seam. -/
def bookMixedPolarPair (j : J) (x : S₀) : Circle×ℝ := (x.1 j,x.2.1 j)

private theorem bookMixedPolarPair_contMDiff (j : J) :
    ContMDiff Iˢ Iᴾ ∞ (bookMixedPolarPair (I:=I) j) := by
  let L := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J↦ℝ) j).comp
    (ContinuousLinearMap.fst ℝ (J→ℝ) (I→ℂ))
  exact ((standardCircleProduct_eval_contMDiff J j).comp contMDiff_fst).prodMk
    (L.contDiff.contMDiff.comp contMDiff_snd)

def bookMixedPolarPairJet (j : J) (x : S₀) : V₀→L[ℝ](E₁×ℝ) :=
  mfderiv Iˢ Iᴾ (bookMixedPolarPair j) x

theorem bookMixedPolarPairJet_momentum (j : J) (x : S₀) (u : V₀) :
    (bookMixedPolarPairJet j x u).2 = u.2.1 j := by
  let L := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : J↦ℝ) j).comp
    (ContinuousLinearMap.fst ℝ (J→ℝ) (I→ℂ))
  have hP := (bookMixedPolarPair_contMDiff (I:=I) j).mdifferentiableAt (x:=x) (by simp)
  have hS := hasMFDerivAt_snd (I:=(𝓡 1)) (I':=𝓘(ℝ,ℝ)) (x:=bookMixedPolarPair j x)
  have hSL := L.hasFDerivAt.hasMFDerivAt (x:=x.2)
  have hM := hSL.comp x (hasMFDerivAt_snd (I:=Iᵀ) (I':=𝓘(ℝ,P₀)) (x:=x))
  have hEq : (Prod.snd : Circle×ℝ→ℝ) ∘ bookMixedPolarPair (I:=I) j =
      L ∘ (Prod.snd : S₀→P₀) := rfl
  have h := mfderiv_comp x hS.mdifferentiableAt hP
  rw [hEq,hM.mfderiv,hS.mfderiv] at h
  exact (congrArg (fun A : V₀→L[ℝ]ℝ↦A u) h).symm

private theorem bookPolarInverse_total_contMDiffAt (b : ℝ) (y : Circle×ℝ) (hy : y.2<b) :
    ContMDiffAt Iᴾ Iᶜ₁ ∞ (actualBookStockPolarInverse b) y := by
  let p : bookPolarStrictFreeDomain b := ⟨y,hy⟩
  have hV : ContMDiff Iᶜ₁ Iᶜ₁ ∞ (Subtype.val : bookPolarNonzeroComplex → ℂ) :=
    contMDiff_subtype_val
  have hF := (hV.comp (bookPolarFreeWrite_smooth b)).contMDiffAt (x:=p)
  exact (contMDiffAt_subtype_iff (x:=p) (f:=actualBookStockPolarInverse b)).mp hF

theorem bookMixedPolarWrite_jet_collapsed (b : J→ℝ) (x : S₀)
    (hx : ∀j,x.2.1 j<b j) (u : V₀) (i : I) :
    (mfderiv Iˢ Iᶜ (actualBookMixedPolarWrite b) x u) (Sum.inl i)=u.2.2 i := by
  let L := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I⊕J↦ℂ) (Sum.inl i)
  let Q := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I↦ℂ) i).comp
    (ContinuousLinearMap.snd ℝ (J→ℝ) (I→ℂ))
  have hF := (bookMixedPolarWrite_total_contMDiffAt (I:=I) b x hx).mdifferentiableAt (by simp)
  have h₁ := L.hasFDerivAt.hasMFDerivAt (x:=actualBookMixedPolarWrite b x)
  have h₂ := (Q.hasFDerivAt.hasMFDerivAt (x:=x.2)).comp x
    (hasMFDerivAt_snd (I:=Iᵀ) (I':=𝓘(ℝ,P₀)) (x:=x))
  have h := mfderiv_comp x h₁.mdifferentiableAt hF
  have hEq : L ∘ actualBookMixedPolarWrite (I:=I) b = Q ∘ (Prod.snd : S₀→P₀) := rfl
  rw [hEq,h₂.mfderiv,h₁.mfderiv] at h
  exact (congrArg (fun A : V₀→L[ℝ]ℂ↦A u) h).symm

theorem bookMixedPolarWrite_jet_free (b : J→ℝ) (x : S₀)
    (hx : ∀j,x.2.1 j<b j) (u : V₀) (j : J) :
    (mfderiv Iˢ Iᶜ (actualBookMixedPolarWrite b) x u) (Sum.inr j)=
      mfderiv Iᴾ Iᶜ₁ (actualBookStockPolarInverse (b j)) (bookMixedPolarPair j x)
        (bookMixedPolarPairJet j x u) := by
  let L := ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : I⊕J↦ℂ) (Sum.inr j)
  have hF := (bookMixedPolarWrite_total_contMDiffAt (I:=I) b x hx).mdifferentiableAt (by simp)
  have h₁ := L.hasFDerivAt.hasMFDerivAt (x:=actualBookMixedPolarWrite b x)
  have hP := (bookMixedPolarPair_contMDiff (I:=I) j).mdifferentiableAt (x:=x) (by simp)
  have hG := (bookPolarInverse_total_contMDiffAt (b j) (bookMixedPolarPair j x) (hx j)).mdifferentiableAt (by simp)
  have h₂ := mfderiv_comp x hG hP
  have h := mfderiv_comp x h₁.mdifferentiableAt hF
  have hEq : L ∘ actualBookMixedPolarWrite (I:=I) b =
      actualBookStockPolarInverse (b j) ∘ bookMixedPolarPair j := rfl
  rw [hEq,h₂,h₁.mfderiv] at h
  exact (congrArg (fun A : V₀→L[ℝ]ℂ↦A u) h).symm

/-- Full ambient tensor pullback for the true finite mixed product:
free factors are period-one angles paired with literal affine moment
coordinates, collapsed factors retain their actual book symplectic
complex tensor even where some or all of them are zero. -/
theorem bookMixedPolarWrite_full_signed_tensor (b : J→ℝ) (x : S₀)
    (hx : ∀j,x.2.1 j<b j) (u v : V₀) :
    (2*Real.pi)⁻¹*complexEuclideanSymplecticTensor
      (mfderiv Iˢ Iᶜ (actualBookMixedPolarWrite b) x u)
      (mfderiv Iˢ Iᶜ (actualBookMixedPolarWrite b) x v) =
    (∑i : I,(2*Real.pi)⁻¹*complexCoordinateArea (u.2.2 i) (v.2.2 i))+
      (∑j : J,(bookStockCircleAngleJet (x.1 j) (bookMixedPolarPairJet j x u).1*v.2.1 j-
        u.2.1 j*bookStockCircleAngleJet (x.1 j) (bookMixedPolarPairJet j x v).1)) := by
  rw [complexEuclideanSymplecticTensor,Finset.mul_sum,Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [bookMixedPolarWrite_jet_collapsed b x hx,bookMixedPolarWrite_jet_collapsed b x hx]
  · apply Finset.sum_congr rfl
    intro j _
    rw [bookMixedPolarWrite_jet_free b x hx, bookMixedPolarWrite_jet_free b x hx]
    have h := actualBookStockPolarInverse_signed_pullback (b j) (bookMixedPolarPair j x) (hx j)
      (bookMixedPolarPairJet j x u) (bookMixedPolarPairJet j x v)
    rwa [bookMixedPolarPairJet_momentum,bookMixedPolarPairJet_momentum] at h

end CannasHarness.Chapter28ActualBookFiniteMixedPolarTensor
