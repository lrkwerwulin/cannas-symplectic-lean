import CannasHarness.Chapter28ActualEmbeddedStabilizerCharacterComparison
import CannasHarness.Chapter28ActualStockAmbientPrimitiveCurveMatching
import CannasHarness.Chapter28ActualBookSlicePositiveScale

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module BigOperators
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualMarkedBookCharacterSliceComparison
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27ActualClosureTorus
open CannasHarness.Chapter28StockProperPeriodSaturation
open CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence
open CannasHarness.Chapter28ActualStockIntegerBasisRealification
open CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockAmbientPrimitiveCurveMatching
open CannasHarness.Chapter28ActualEmbeddedStabilizerCharacterComparison
open CannasHarness.Chapter28ActualMatchedComplexSliceReindex
open CannasHarness.Chapter28ActualBookSlicePositiveScale

variable {n : ℕ} {I J K : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq (I⊕J)]
variable (B : Basis (I⊕J) ℤ (Fin n→ℤ)) (H : Subgroup (Fin n→Circle))
variable (hH : range (fun z : I→Circle↦actualStockBasisTorusIso B (stockLeftCirclePart z))=
  (H:Set (Fin n→Circle)))
local notation "F" => (actualStockBasisTorusIso B)
local notation "mark" => (actualMarkedEmbeddedStabilizerIso F H hH)
local notation "T" => (Fin n→Circle)
local notation "D" => (CircleProductModel (Fin n))
local notation "IT" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance actualAmbientStockAtlas : ChartedSpace D T := standardCircleProductChartedSpace (Fin n)

/-- The actual left-factor inserted period-one circle, under the
actual ambient integer matrix, IS the original ambient stock
one-parameter curve of that particular primitive column. -/
theorem actualMarkedBookPrimitive_ambient_curve (i : I) (t : ℝ) :
    (mark (Pi.mulSingle i (Circle.exp (2*Real.pi*t)))).val=
      actualStockPeriodExp (K:=Fin n) (t•stockIntegralPeriodCast (B (Sum.inl i))) := by
  let x : I→ℝ := Pi.single i t
  have hx : actualTorusPeriodization x=Pi.mulSingle i (Circle.exp (2*Real.pi*t)) := by
    funext k
    by_cases hk : k=i
    · subst k
      simp [x,actualTorusPeriodization,periodOneCircle]
    · simp [x,actualTorusPeriodization,periodOneCircle,hk]
  have he : actualStockBasisRealCoordinates B (stockLeftRealPart (J:=J) x)=
      t•stockIntegralPeriodCast (B (Sum.inl i)) := by
    rw [stockRealCoordinates_left_eq_cols_sum]
    simp [x,Pi.single_apply]
  rw [actualMarkedEmbeddedStabilizerIso_val,←hx,←stockPeriodization_leftPart,
    actualStockBasisTorusIso_periodization,he]
  rfl

/-- Identification of primitive curves inside the SAME full
subgroup from the true ambient initial tangent, for all times.
No selection of unrelated angular coordinates is used. -/
theorem actualMarkedBookPrimitive_eq_of_nativeJet (i : I)
    (γ : ℝ→H) (h0 : (γ 0).val=(1:T))
    (hMul : ∀ t s : ℝ,γ (t+s)=γ t*γ s)
    (hJet : HasMFDerivAt IR IT (fun s : ℝ↦(γ s).val) 0
      (ContinuousLinearMap.toSpanSingleton ℝ
        (actualStockPeriodExponentialJet (K:=Fin n) (stockIntegralPeriodCast (B (Sum.inl i)))))) :
    ∀ t : ℝ,γ t=mark (Pi.mulSingle i (Circle.exp (2*Real.pi*t))) := by
  have hMul' (t s : ℝ) : (γ (t+s)).val=(γ t).val*(γ s).val := congrArg Subtype.val (hMul t s)
  have h := actualStockAmbientPrimitiveCurve_eq_stockPeriodLine _ (fun s↦(γ s).val) h0 hMul' hJet
  intro t
  apply Subtype.ext
  exact (congrFun h t).trans (actualMarkedBookPrimitive_ambient_curve B H hH i t).symm

/-- Comparison character is evaluation of the genuine inverse
embedded left factor, not an arbitrarily assigned family. -/
def actualMarkedBookCharacter (i : I) : H→*Circle where
  toFun g := (mark).symm g i
  map_one' := by rw [map_one];rfl
  map_mul' a b := by rw [map_mul];rfl

/-- Once the original primitive native curves have been certified
in the marked ambient torus, their actual phases characterize the
old slice action on all of the embedded stabilizer. -/
theorem actualOriginalSliceCharacter_eq_markedBook
    (γ : I→ℝ→H) (h0 : ∀ i,(γ i 0).val=(1:T))
    (hMul : ∀ (i : I)(t s : ℝ),γ i (t+s)=γ i t*γ i s)
    (hJet : ∀ i,HasMFDerivAt IR IT (fun s : ℝ↦(γ i s).val) 0
      (ContinuousLinearMap.toSpanSingleton ℝ
        (actualStockPeriodExponentialJet (K:=Fin n) (stockIntegralPeriodCast (B (Sum.inl i))))))
    (χ : I→H→*Circle)
    (hPh : ∀ (j i : I)(t : ℝ),
      χ j (γ i t)=Pi.mulSingle (M:=fun _ : I↦Circle) i (Circle.exp (2*Real.pi*t)) j) :
    ∀ j,χ j=actualMarkedBookCharacter B H hH j := by
  have hCurve (i : I)(t : ℝ) := actualMarkedBookPrimitive_eq_of_nativeJet B H hH i
    (γ i) (h0 i) (hMul i) (hJet i) t
  intro j
  apply MonoidHom.ext
  intro g
  exact actualMarkedEmbeddedCharacter_eq_of_primitivePhases F H hH j (χ j)
    (fun i t↦(congrArg (χ j) (hCurve i t)).symm.trans (hPh j i t)) g

variable [Fintype K]

/-- Same actual markings give a genuine equivariant complex linear
slice comparison with both exact normalized tensors and moment
contributions. This is a slice-coordinate theorem, not the
nonlinear original orbit comparison. -/
theorem actualMarkedBookSlice_matches_original_Phases {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (γ : I→ℝ→H) (h0 : ∀ i,(γ i 0).val=(1:T))
    (hMul : ∀ (i : I)(t s : ℝ),γ i (t+s)=γ i t*γ i s)
    (hJet : ∀ i,HasMFDerivAt IR IT (fun s : ℝ↦(γ i s).val) 0
      (ContinuousLinearMap.toSpanSingleton ℝ
        (actualStockPeriodExponentialJet (K:=Fin n) (stockIntegralPeriodCast (B (Sum.inl i))))))
    (χ : I→H→*Circle)
    (hPh : ∀ (j i : I)(t : ℝ),
      χ j (γ i t)=Pi.mulSingle (M:=fun _ : I↦Circle) i (Circle.exp (2*Real.pi*t)) j)
    (e : K≃I) (u : I→(V→L[ℝ]ℝ)) (v : K→(V→L[ℝ]ℝ)) (hv : ∀k,v k=u (e k)) :
    let C := actualBookSliceReindex e
    (∀ g z,C (actualComplexSliceCharacterAction χ g z)=
      actualComplexSliceCharacterAction (actualMarkedBookCharacter B H hH ∘ e) g (C z)) ∧
    (∀ x y,(2*Real.pi)⁻¹*actualStandardSlicePair (C x) (C y)=actualStandardSlicePair x y) ∧
    ∀ z,actualBookNormalizedSliceMoment v (C z)=actualStandardSliceMoment u z := by
  dsimp only
  have hχ := actualOriginalSliceCharacter_eq_markedBook B H hH γ h0 hMul hJet χ hPh
  exact ⟨fun g z↦actualBookSliceReindex_intertwines e χ
    (actualMarkedBookCharacter B H hH ∘ e) (fun k↦(hχ (e k)).symm) g z,
    actualBookSliceReindex_symplectic e,actualBookSliceReindex_preserves_moment e u v hv⟩

end CannasHarness.Chapter28ActualMarkedBookCharacterSliceComparison
