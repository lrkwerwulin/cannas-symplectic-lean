import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-! Actual splitting and same-source-model inverse chart for a
finite-dimensional-target submersion. No projection normal form is
assumed, and the model in the inverse theorem is not enlarged. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000
noncomputable section
open Set Function Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch30BookCircle

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The first coordinate of the actual continuous splitting is the
given surjection. The complementary factor is its literal kernel. -/
theorem exists_actual_surjection_functional_split (D : E→L[ℝ]F) (hD : Surjective D) :
    ∃ L : E ≃L[ℝ] F×LinearMap.ker D.toLinearMap, ∀ x, (L x).1=D x := by
  obtain ⟨J,hJ⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hD)
  have hDJ (x : F) : D (J x)=x := congrArg (fun T : F→L[ℝ]F => T x) hJ
  let K := LinearMap.ker D.toLinearMap
  let Q : E→L[ℝ]E := ContinuousLinearMap.id ℝ E-J.comp D
  have hQ (u : E) : Q u∈K := by
    change D (u-J (D u))=0
    rw [map_sub,hDJ,sub_self]
  let A : E→L[ℝ]F×K := D.prod (Q.codRestrict K hQ)
  let B : F×K→L[ℝ]E := J.comp (ContinuousLinearMap.fst ℝ F K) +
    K.subtypeL.comp (ContinuousLinearMap.snd ℝ F K)
  have hA (u : E) : (A u).1=D u := rfl
  have hB (u : F×K) : B u=J u.1+(u.2:E) := rfl
  have hBA : LeftInverse B A := by
    intro u
    change J (D u)+(u-J (D u))=u
    abel
  have hAB : RightInverse B A := by
    rintro ⟨x,k⟩
    have hk : D k.1=0 := k.2
    have hDk : D (J x+(k:E))=x := by rw [map_add,hDJ,hk,add_zero]
    apply Prod.ext
    · rw [hA,hB]
      exact hDk
    · apply Subtype.ext
      change B (x,k)-J (D (B (x,k)))=(k:E)
      rw [hB,hDk]
      abel
  exact ⟨ContinuousLinearEquiv.equivOfInverse A B hBA hAB,hA⟩

variable [CompleteSpace E]

/-- Native inverse-function chart after an exact finite-dimensional
surjective derivative. The inverse is genuinely C¹ at the origin. -/
theorem actual_submersion_C1_projection_in_same_model
    (f : E→F) (x : E) (hF : ContDiffAt ℝ ∞ f x) (hN : Surjective (fderiv ℝ f x)) :
    let D := fderiv ℝ f x
    ∃ a : OpenPartialHomeomorph E E, x∈a.source ∧ a x=0 ∧
      ContDiffAt ℝ 1 a.symm 0 ∧ ∀ y, f y=f x+D (a y) := by
  let D := fderiv ℝ f x
  let K := LinearMap.ker D.toLinearMap
  obtain ⟨L,hL⟩ := exists_actual_surjection_functional_split D hN
  let B : E→L[ℝ]K := (ContinuousLinearMap.snd ℝ F K).comp L.toContinuousLinearMap
  let T : E→F×K := fun y => (f y-f x,B (y-x))
  let Q : E→E := L.symm ∘ T
  have hB : ContDiff ℝ ∞ (fun y : E => B (y-x)) := by
    simpa only [map_sub] using B.contDiff.sub (contDiff_const (c:=B x))
  have hTat : ContDiffAt ℝ ∞ T x := (hF.sub contDiffAt_const).prodMk hB.contDiffAt
  have hQat : ContDiffAt ℝ ∞ Q x := L.symm.contDiff.contDiffAt.comp x hTat
  have hFD : HasFDerivAt f D x := (hF.differentiableAt (by simp)).hasFDerivAt
  have hBD : HasFDerivAt (fun y => B (y-x)) B x := by
    simpa only [map_sub] using B.hasFDerivAt.sub_const (B x)
  have hDL : D.prod B=L.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro u
    exact Prod.ext (hL u).symm rfl
  have hDT : HasFDerivAt T L.toContinuousLinearMap x := hDL ▸ (hFD.sub_const (f x)).prodMk hBD
  have hLin : L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap=
      (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro y
    exact L.symm_apply_apply y
  have hQ' : HasFDerivAt Q (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap x :=
    hLin ▸ (L.symm.toContinuousLinearMap.hasFDerivAt.comp x hDT)
  let a := hQat.toOpenPartialHomeomorph Q hQ' (by simp)
  have hx : x∈a.source := hQat.mem_toOpenPartialHomeomorph_source hQ' (by simp)
  have h0 : Q x=0 := by simp [Q,T]
  have hInv : ContDiffAt ℝ ∞ a.symm (Q x) := hQat.to_localInverse hQ' (by simp)
  rw [h0] at hInv
  refine ⟨a,hx,h0,hInv.of_le (by simp),fun y => ?_⟩
  change f y=f x+D (L.symm (T y))
  rw [←hL (L.symm (T y)),L.apply_symm_apply]
  change f y=f x+(f y-f x)
  abel

#print axioms exists_actual_surjection_functional_split
#print axioms actual_submersion_C1_projection_in_same_model
end CannasHarness.Smooth.Ch30BookCircle
