import CannasHarness.Chapter27ActualIrrationalLineClosureTorus
import CannasHarness.Chapter27ActualNativePeriodizationJet
import CannasHarness.Chapter27ActualIntegerTransposeMoment

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 23000000

noncomputable section
open Set Function
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch27ActualClosureTorus
open Ch27ClosedLiftLattice Ch27NativeMomentRegularity Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Actual real linear combination of the very same literal integer
columns used in the native monomial hom. -/
def actualRealIntegerColumnSum (k : J → I → ℤ) : (J → ℝ) →L[ℝ] (I → ℝ) :=
  (Fintype.linearCombination ℝ (fun j => realIntegerLatticePoint (k j))).toContinuousLinearMap

omit [Fintype I] in
@[simp] theorem actualRealIntegerColumnSum_apply (k : J → I → ℤ) (t : J → ℝ) :
    actualRealIntegerColumnSum k t = ∑ j, t j • realIntegerLatticePoint (k j) := rfl

/-- Genuine native tangent calibration. The two actual normalized
periodization jets commute with the real coordinate matrix and the
earlier verified native integer torus differential. -/
theorem actual_native_integer_and_periodization_jets_commute (k : J → I → ℤ) :
    (integerMatrixCLM (fun i j => k j i)).comp (actualNativePeriodizationJet (I := J)) =
      (actualNativePeriodizationJet (I := I)).comp (actualRealIntegerColumnSum k) := by
  letI := standardCircleProductChartedSpace J
  letI := standardCircleProductChartedSpace I
  let A : I → J → ℤ := fun i j => k j i
  let g : (J → Circle) → (I → Circle) := integerTorusHom A
  let FJ : (J → ℝ) → (J → Circle) := actualTorusPeriodization
  let FI : (I → ℝ) → (I → Circle) := actualTorusPeriodization
  let L := actualRealIntegerColumnSum k
  let Jp := actualNativePeriodizationJet (I := J)
  let Ip := actualNativePeriodizationJet (I := I)
  let dg (z : J → Circle) : CircleProductModel J →L[ℝ] CircleProductModel I :=
    mfderiv 𝓘(ℝ,CircleProductModel J) 𝓘(ℝ,CircleProductModel I) g z
  let di (x : I → ℝ) : (I → ℝ) →L[ℝ] CircleProductModel I :=
    mfderiv 𝓘(ℝ,I → ℝ) 𝓘(ℝ,CircleProductModel I) FI x
  have hg : ContMDiff 𝓘(ℝ,CircleProductModel J) 𝓘(ℝ,CircleProductModel I) ∞ g :=
    integerTorusHom_smooth A
  have hFJ : ContMDiff 𝓘(ℝ,J → ℝ) 𝓘(ℝ,CircleProductModel J) ∞ FJ :=
    actualTorusPeriodization_contMDiff
  have hFI : ContMDiff 𝓘(ℝ,I → ℝ) 𝓘(ℝ,CircleProductModel I) ∞ FI :=
    actualTorusPeriodization_contMDiff
  have he : g ∘ FJ = FI ∘ L := funext (actual_integer_torus_commutes_real_periodization k)
  have hLeft : (show (J → ℝ) →L[ℝ] CircleProductModel I from
      mfderiv 𝓘(ℝ,J → ℝ) 𝓘(ℝ,CircleProductModel I) (g ∘ FJ) 0) =
        (dg (FJ 0)).comp Jp :=
    mfderiv_comp (0 : J → ℝ) (hg.mdifferentiableAt (x := FJ 0) (by simp))
      (hFJ.mdifferentiableAt (by simp))
  have hL : MDifferentiableAt 𝓘(ℝ,J → ℝ) 𝓘(ℝ,I → ℝ) L 0 :=
    L.differentiableAt.mdifferentiableAt
  let DL : (J → ℝ) →L[ℝ] (I → ℝ) := mfderiv 𝓘(ℝ,J → ℝ) 𝓘(ℝ,I → ℝ) L 0
  have hL' : DL=L := L.hasFDerivAt.hasMFDerivAt.mfderiv
  have hR0 : (show (J → ℝ) →L[ℝ] CircleProductModel I from
      mfderiv 𝓘(ℝ,J → ℝ) 𝓘(ℝ,CircleProductModel I) (FI ∘ L) 0) =
        (di (L 0)).comp DL :=
    mfderiv_comp (0 : J → ℝ) (hFI.mdifferentiableAt (x := L 0) (by simp)) hL
  have hDi : di (L 0)=Ip := congrArg di (map_zero L)
  have hDg : dg (FJ 0)=integerMatrixCLM A :=
    (congrArg dg actualTorusPeriodization_zero).trans (actual_integer_torus_derivative A)
  let d₀ (g : (J → ℝ) → (I → Circle)) : (J → ℝ) →L[ℝ] CircleProductModel I :=
    mfderiv 𝓘(ℝ,J → ℝ) 𝓘(ℝ,CircleProductModel I) g 0
  change (integerMatrixCLM A).comp Jp = Ip.comp L
  calc
    _ = (dg (FJ 0)).comp Jp := congrArg (fun d => d.comp Jp) hDg.symm
    _ = d₀ (g ∘ FJ) := hLeft.symm
    _ = d₀ (FI ∘ L) := congrArg d₀ he
    _ = (di (L 0)).comp DL := hR0
    _ = _ := congrArg₂ (fun d L => d.comp L) hDi hL'

omit [Fintype J] in
/-- Every genuine original native Lie direction has an actual
standard-torus parameterization of its TRUE one-parameter closure
and a concrete native generator lift. The earlier A-transpose then
preserves evaluation on this exact direction, not a surrogate scalar. -/
theorem actual_original_native_direction_closure_and_generator_lift
    (X : CircleProductModel I) :
    ∃ (w : I → ℝ) (n : ℕ) (k : Fin n → I → ℤ) (Y : CircleProductModel (Fin n)),
      actualNativePeriodizationJet w=X ∧
      LinearIndependent ℝ (fun j => realIntegerLatticePoint (k j)) ∧
      range (integerTorusHom (fun i j => k j i)) =
        closure (range (fun t : ℝ => actualTorusPeriodization (t • w))) ∧
      integerMatrixCLM (fun i j => k j i) Y=X ∧
      ∀ ℓ : CircleProductModel I →L[ℝ] ℝ,
        integerTransposeCovector (fun i j => k j i) ℓ Y=ℓ X := by
  obtain ⟨w,hw⟩ := (actual_native_periodization_jet_bijective (I := I)).2 X
  obtain ⟨n,k,_hn,hI,_hs,hW,hC⟩ := actual_original_real_line_closure_has_native_torus_image w
  obtain ⟨t,ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hW
  let Y := actualNativePeriodizationJet t
  have hJ := congrArg (fun F : (Fin n → ℝ) →L[ℝ] CircleProductModel I => F t)
    (actual_native_integer_and_periodization_jets_commute k)
  change integerMatrixCLM (fun i j => k j i) Y =
    actualNativePeriodizationJet (actualRealIntegerColumnSum k t) at hJ
  have hA : actualRealIntegerColumnSum k t=w := ht
  rw [hA,hw] at hJ
  refine ⟨w,n,k,Y,hw,hI,hC,hJ,?_⟩
  intro ℓ
  change ℓ (integerMatrixCLM (fun i j => k j i) Y)=ℓ X
  rw [hJ]

#print axioms actual_native_integer_and_periodization_jets_commute
#print axioms actual_original_native_direction_closure_and_generator_lift
end CannasHarness.Smooth.Ch27ActualClosureTorus
