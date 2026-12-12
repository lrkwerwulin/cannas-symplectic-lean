import CannasHarness.Chapter30NativeCouplingContraction
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Pointwise actual ambient zero-slice comparison for Cannas 30.6.
The transverse vector and entire tangent product isomorphism are
constructed rather than input. The normal direction has dμ = 1. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000

noncomputable section
open Set Function
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Construct a normalized transverse vector and a genuine continuous
linear tangent splitting with the exact original coupling sign.
The ambient alternating identity includes both normal variables. -/
theorem native_signed_transverse_split
    (ω : E [⋀^Fin 2]→L[ℝ] ℝ)
    (hω : ∀ u : E, (∀ v : E, ω ![u,v]=0) → u=0)
    (A : F →L[ℝ] E) (B : E →L[ℝ] ℝ)
    (hA : Injective A) (hK : LinearMap.range A.toLinearMap=LinearMap.ker B.toLinearMap)
    (α : F →L[ℝ] ℝ) (X : F) (hα : α X=1)
    (hHam : ∀ v : E, B v=ω ![A X,v]) :
    ∃ (Y : E) (e : (F × ℝ) ≃L[ℝ] E),
      B Y=1 ∧
      (∀ (u : F), ω ![Y,A u]= -α u) ∧
      (∀ u t, e (u,t)=A u+t • Y) ∧
      (∀ u t, B (e (u,t))=t) ∧
      ∀ (u v : F) (s t : ℝ),
        ω ![e (u,s),e (v,t)] = ω ![A u,A v]+α u*t-s*α v := by
  let L : E →L[ℝ] F := A.toLinearMap.leftInverse.toContinuousLinearMap
  have hL (u : F) : L (A u)=u :=
    A.toLinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hA) u
  let Ω := nativePairContraction ω
  let a : E →L[ℝ] ℝ := -(α.comp L)
  obtain ⟨Y,hY⟩ := nativePairContraction_surjective ω hω a
  have hY' (u : F) : Ω Y (A u)= -α u := by
    have h := congrArg (fun m : E →L[ℝ] ℝ => m (A u)) hY
    change Ω Y (A u)= -α (L (A u)) at h
    rw [hL] at h
    exact h
  have hB' (v : E) : B v=Ω (A X) v := (hHam v).trans (nativePairContraction_eval ω (A X) v).symm
  have hBY : B Y=1 := by
    rw [hB']
    change nativePairContraction ω (A X) Y=1
    rw [nativePairContraction_swap]
    change -Ω Y (A X)=1
    rw [hY',hα,neg_neg]
  have hBA (u : F) : B (A u)=0 := by
    have hm : A u∈LinearMap.range A.toLinearMap := ⟨u,rfl⟩
    rw [hK] at hm
    exact hm
  let J : F × ℝ →L[ℝ] E := A.coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight Y)
  let Q : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - B.smulRight Y
  let P : E →L[ℝ] F × ℝ := (L.comp Q).prod B
  have hBJ (q : F × ℝ) : B (J q)=q.2 := by
    change B (A q.1+q.2 • Y)=q.2
    rw [map_add,hBA,map_smul,hBY,smul_eq_mul,mul_one,zero_add]
  have hQ (v : E) : Q v∈LinearMap.range A.toLinearMap := by
    rw [hK]
    change B (v-B v • Y)=0
    rw [map_sub,map_smul,hBY,smul_eq_mul,mul_one,sub_self]
  have hP (q : F × ℝ) : P (J q)=q := by
    change (L (J q-B (J q) • Y),B (J q))=q
    rw [hBJ]
    change (L ((A q.1+q.2 • Y)-q.2 • Y),q.2)=q
    rw [add_sub_cancel_right,hL]
  have hJ (v : E) : J (P v)=v := by
    obtain ⟨u,hu⟩ := hQ v
    change A u=Q v at hu
    change A (L (Q v))+B v • Y=v
    rw [← hu,hL u,hu]
    change (v-B v • Y)+B v • Y=v
    abel
  let e : (F × ℝ) ≃L[ℝ] E :=
    {toLinearEquiv := LinearEquiv.ofLinear J.toLinearMap P.toLinearMap
      (LinearMap.ext hJ) (LinearMap.ext hP)
     continuous_toFun := J.continuous
     continuous_invFun := P.continuous}
  refine ⟨Y,e,hBY,?_,fun _ _ => rfl,fun u t => hBJ (u,t),?_⟩
  · intro u
    exact (nativePairContraction_eval ω Y (A u)).symm.trans (hY' u)
  · intro u v s t
    have huY : Ω (A u) Y=α u := by
      change nativePairContraction ω (A u) Y=α u
      rw [nativePairContraction_swap]
      change -Ω Y (A u)=α u
      rw [hY',neg_neg]
    have hYY : Ω Y Y=0 := nativePairContraction_self ω Y
    change ω ![A u+s • Y,A v+t • Y]=ω ![A u,A v]+α u*t-s*α v
    rw [← nativePairContraction_eval,← nativePairContraction_eval]
    change Ω (A u+s • Y) (A v+t • Y)=Ω (A u) (A v)+α u*t-s*α v
    simp only [map_add,map_smul,add_apply,smul_apply,
      smul_eq_mul,huY,hY',hYY,mul_zero,add_zero]
    ring

#print axioms native_signed_transverse_split
end CannasHarness.Smooth.Ch30ActualCircleCoupling
