import CannasHarness.Chapter11HoferNativeControlledOpenBallChart
import CannasHarness.Chapter30ActualOpenSmoothPartialInverse

/-! The honest difference of two local parameter maps. At an immersed
transverse pair, its derivative is invertible and the existing native
smooth inverse function theorem supplies an actual local inverse. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 650000
noncomputable section
open Set Function Manifold
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeIntersection
open Ch30NativeOpenInverse
variable {X Y V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def nativeHoferTwoParameterDifferenceLinear (A : X→L[ℝ]V) (B : Y→L[ℝ]V) :
    X×Y→L[ℝ]V :=
  A.comp (ContinuousLinearMap.fst ℝ X Y)-B.comp (ContinuousLinearMap.snd ℝ X Y)

theorem native_hofer_two_parameter_difference_has_derivative
    {f : X→V} {g : Y→V} {x : X} {y : Y} {A : X→L[ℝ]V} {B : Y→L[ℝ]V}
    (hA : HasFDerivAt f A x) (hB : HasFDerivAt g B y) :
    HasFDerivAt (fun q : X×Y=>f q.1-g q.2) (nativeHoferTwoParameterDifferenceLinear A B) (x,y) :=
  (hA.comp (x,y) hasFDerivAt_fst).sub (hB.comp (x,y) hasFDerivAt_snd)

theorem native_hofer_transverse_two_parameter_difference_linear_injective
    (A : X→L[ℝ]V) (B : Y→L[ℝ]V) (hA : Injective A) (hB : Injective B)
    (hTr : Disjoint A.toLinearMap.range B.toLinearMap.range) :
    Injective (nativeHoferTwoParameterDifferenceLinear A B) := by
  let D := nativeHoferTwoParameterDifferenceLinear A B
  have hK (q : X×Y) (hq : D q=0) : q=0 := by
    have hEq : A q.1=B q.2 := sub_eq_zero.mp (show A q.1-B q.2=0 from hq)
    have hLeft : A q.1∈A.toLinearMap.range := ⟨q.1,rfl⟩
    have hRight : A q.1∈B.toLinearMap.range := ⟨q.2,hEq.symm⟩
    have hZ := Submodule.disjoint_def.mp hTr (A q.1) hLeft hRight
    exact Prod.ext (hA (hZ.trans (map_zero A).symm))
      (hB (hEq.symm.trans (hZ.trans (map_zero B).symm)))
  intro p q he
  exact sub_eq_zero.mp (hK (p-q) (by rw [map_sub,he,sub_self]))

theorem native_hofer_transverse_two_parameter_difference_linear_equiv
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ (X×Y)=Module.finrank ℝ V)
    (A : X→L[ℝ]V) (B : Y→L[ℝ]V) (hA : Injective A) (hB : Injective B)
    (hTr : Disjoint A.toLinearMap.range B.toLinearMap.range) :
    ∃ L : (X×Y)≃L[ℝ]V,L.toContinuousLinearMap=nativeHoferTwoParameterDifferenceLinear A B := by
  let D := nativeHoferTwoParameterDifferenceLinear A B
  have hD : Injective D.toLinearMap := native_hofer_transverse_two_parameter_difference_linear_injective A B hA hB hTr
  let L := (D.toLinearMap.linearEquivOfInjective hD hdim).toContinuousLinearEquiv
  exact ⟨L,rfl⟩

theorem native_hofer_actual_transverse_difference_open_smooth_inverse_and_unique_pair
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ (X×Y)=Module.finrank ℝ V)
    {f : X→V} {g : Y→V} {U : Set X} {W : Set Y} (hU : IsOpen U) (hW : IsOpen W)
    {x : X} {y : Y} (hx : x∈U) (hy : y∈W)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g W)
    {A : X→L[ℝ]V} {B : Y→L[ℝ]V} (hAd : HasFDerivAt f A x) (hBd : HasFDerivAt g B y)
    (hA : Injective A) (hB : Injective B)
    (hTr : Disjoint A.toLinearMap.range B.toLinearMap.range) (hMeet : f x=g y) :
    let Δ : X×Y→V := fun q=>f q.1-g q.2
    ∃ e : PartialDiffeomorph 𝓘(ℝ,X×Y) 𝓘(ℝ,V) (X×Y) V ∞,
      (x,y)∈e.source ∧ e.source⊆U×ˢW ∧ (e : X×Y→V)=Δ ∧
      (0:V)∈e.target ∧ e.symm 0=(x,y) ∧ ∀ q∈e.source,Δ q=0↔q=(x,y) := by
  letI : CompleteSpace (X×Y) := FiniteDimensional.complete ℝ (X×Y)
  let Δ : X×Y→V := fun q=>f q.1-g q.2
  have hΔ : ContDiffOn ℝ ∞ Δ (U×ˢW) :=
    (hf.comp contDiffOn_fst (fun _ h=>h.1)).sub (hg.comp contDiffOn_snd (fun _ h=>h.2))
  obtain ⟨L,hL⟩ := native_hofer_transverse_two_parameter_difference_linear_equiv hdim A B hA hB hTr
  have hDer : HasFDerivAt Δ L.toContinuousLinearMap (x,y) := by
    rw [hL]
    exact native_hofer_two_parameter_difference_has_derivative hAd hBd
  obtain ⟨e,he,heU,hEq⟩ := exists_actual_open_partial_inverse Δ (hU.prod hW) (show (x,y)∈U×ˢW from ⟨hx,hy⟩)
    hΔ L hDer
  have hAt : e (x,y)=0 := (congrFun hEq (x,y)).trans (sub_eq_zero.mpr hMeet)
  have hTarget : (0:V)∈e.target := hAt ▸ e.toPartialEquiv.map_source he
  have hBack : e.symm (0:V)=(x,y) := by
    rw [←hAt]
    exact e.toPartialEquiv.left_inv he
  refine ⟨e,he,heU,hEq,hTarget,hBack,?_⟩
  intro q hq
  constructor
  · intro h
    exact e.toPartialEquiv.injOn hq he ((congrFun hEq q).trans (h.trans hAt.symm))
  · rintro rfl
    exact sub_eq_zero.mpr hMeet

#print axioms native_hofer_two_parameter_difference_has_derivative
#print axioms native_hofer_transverse_two_parameter_difference_linear_injective
#print axioms native_hofer_transverse_two_parameter_difference_linear_equiv
#print axioms native_hofer_actual_transverse_difference_open_smooth_inverse_and_unique_pair
end CannasHarness.Smooth.Ch11HoferNativeIntersection
