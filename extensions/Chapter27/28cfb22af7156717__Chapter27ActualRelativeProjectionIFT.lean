import CannasHarness.Chapter27ActualRegularLeafDerivativeSplit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000

noncomputable section
open Set Function Topology
open scoped ContDiff
namespace CannasHarness.Smooth.Ch27ActualRegularLeaf

variable {F Y Z : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Split the actual derivative relative to the unchanged normal
coordinate. The original first derivative is not diagonal; the cross
term on Z is kept in the genuine inverse. -/
theorem actual_relative_derivative_equiv (A : F × Z →L[ℝ] Y)
    (hA : Surjective (A.comp (ContinuousLinearMap.inl ℝ F Z))) :
    let A₁ := A.comp (ContinuousLinearMap.inl ℝ F Z)
    let K := LinearMap.ker A₁.toLinearMap
    ∃ L : (F × Z) ≃L[ℝ] (Y × (K × Z)),
      (∀ u : F × Z, (L u).1 = A u) ∧
      (∀ u : F × Z, (L u).2.2 = u.2) := by
  let A₁ := A.comp (ContinuousLinearMap.inl ℝ F Z)
  let A₂ := A.comp (ContinuousLinearMap.inr ℝ F Z)
  let K := LinearMap.ker A₁.toLinearMap
  obtain ⟨S,hS⟩ := actual_surj_clm_right_inverse A₁ hA
  have hSplit (u : F) (v : Z) : A (u,v) = A₁ u + A₂ v :=
    (congrArg A (Prod.ext (add_zero u) (zero_add v) : (u,0)+(0,v)=(u,v))).symm.trans
      (A.map_add (u,0) (0,v))
  let Q : F →L[ℝ] F := ContinuousLinearMap.id ℝ F - S.comp A₁
  have hQ (u : F) : Q u∈K := by
    change A₁ (u-S (A₁ u))=0
    rw [map_sub,hS,sub_self]
  let QK := Q.codRestrict K hQ
  let D : F × Z →L[ℝ] (Y × (K × Z)) :=
    A.prod ((QK.comp (ContinuousLinearMap.fst ℝ F Z)).prod (ContinuousLinearMap.snd ℝ F Z))
  let W := Y × (K × Z)
  let pY := ContinuousLinearMap.fst ℝ Y (K × Z)
  let pK := (ContinuousLinearMap.fst ℝ K Z).comp (ContinuousLinearMap.snd ℝ Y (K × Z))
  let pZ := (ContinuousLinearMap.snd ℝ K Z).comp (ContinuousLinearMap.snd ℝ Y (K × Z))
  let V : W →L[ℝ] F × Z :=
    ((K.subtypeL.comp pK) + S.comp (pY-A₂.comp pZ)).prod pZ
  have hVD : LeftInverse V D := by
    rintro ⟨u,v⟩
    change (u-S (A₁ u) + S (A (u,v)-A₂ v),v)=(u,v)
    rw [hSplit,add_sub_cancel_right,sub_add_cancel]
  have hDV : RightInverse V D := by
    rintro ⟨y,k,z⟩
    have hk : A₁ (k : F)=0 := k.2
    let t := (k : F)+S (y-A₂ z)
    have hAt : A₁ t = y-A₂ z := by
      change A₁ ((k : F)+S (y-A₂ z))=y-A₂ z
      rw [map_add,hk,hS,zero_add]
    change (A (t,z),(QK t,z))=(y,(k,z))
    apply Prod.ext
    · change A (t,z)=y
      rw [hSplit,hAt,sub_add_cancel]
    · have hK' : QK t=k := by
        apply Subtype.ext
        change t-S (A₁ t)=(k : F)
        rw [hAt]
        exact add_sub_cancel_right (k : F) (S (y-A₂ z))
      exact Prod.ext hK' rfl
  let L : (F × Z) ≃L[ℝ] W :=
    { toLinearEquiv := LinearEquiv.ofLinear D.toLinearMap V.toLinearMap
        (LinearMap.ext hDV) (LinearMap.ext hVD)
      continuous_toFun := D.continuous
      continuous_invFun := V.continuous }
  exact ⟨L,fun _ => rfl,fun _ => rfl⟩

variable [CompleteSpace F] [CompleteSpace Y] [CompleteSpace Z]

omit [CompleteSpace Y] in
/-- Actual relative inverse function theorem. The first coordinate
is the original nonlinear constraint shifted by its exact original
value, while the last coordinate is precisely UNCHANGED. This permits
real level restriction without perturbing the signed quadratic terms. -/
theorem actual_relative_constraint_projection_chart (P : F × Z → Y)
    (U : Set (F × Z)) (hU : IsOpen U) (h0 : (0 : F × Z)∈U)
    (hP : ContDiffOn ℝ ∞ P U)
    (hA : Surjective ((fderiv ℝ P 0).comp (ContinuousLinearMap.inl ℝ F Z))) :
    let A₁ := (fderiv ℝ P 0).comp (ContinuousLinearMap.inl ℝ F Z)
    let K := LinearMap.ker A₁.toLinearMap
    ∃ a : OpenPartialHomeomorph (F × Z) (Y × (K × Z)),
      (0 : F × Z)∈a.source ∧ a 0=0 ∧
      (∀ q : F × Z, (a q).1 = P q-P 0) ∧
      ∀ q : F × Z, (a q).2.2=q.2 := by
  let A := fderiv ℝ P 0
  let A₁ := A.comp (ContinuousLinearMap.inl ℝ F Z)
  let K := LinearMap.ker A₁.toLinearMap
  obtain ⟨L,hL,hZ⟩ := actual_relative_derivative_equiv A hA
  let B : (F × Z) →L[ℝ] K × Z :=
    (ContinuousLinearMap.snd ℝ Y (K × Z)).comp L.toContinuousLinearMap
  let T : (F × Z) → Y × (K × Z) := fun q => (P q-P 0,B q)
  have hp : ContDiffAt ℝ ∞ P 0 := (hP 0 h0).contDiffAt (hU.mem_nhds h0)
  have ht : ContDiffAt ℝ ∞ T 0 := (hp.sub contDiffAt_const).prodMk B.contDiff.contDiffAt
  have hP' : HasFDerivAt P A 0 := (hp.differentiableAt (by simp)).hasFDerivAt
  have hLB : A.prod B = L.toContinuousLinearMap := ContinuousLinearMap.ext fun u =>
    Prod.ext (hL u).symm rfl
  have hT : HasFDerivAt T L.toContinuousLinearMap 0 :=
    hLB ▸ (hP'.sub_const (P 0)).prodMk B.hasFDerivAt
  let a := ht.toOpenPartialHomeomorph T hT (by simp)
  have ha : (0 : F × Z) ∈ a.source := ht.mem_toOpenPartialHomeomorph_source hT (by simp)
  have hZ' (q : F × Z) : (a q).2.2 = q.2 := hZ q
  exact ⟨a,ha,by change (P 0-P 0,B 0)=0; rw [sub_self,map_zero]; rfl,fun _ => rfl,hZ'⟩

#print axioms actual_relative_derivative_equiv
#print axioms actual_relative_constraint_projection_chart
end CannasHarness.Smooth.Ch27ActualRegularLeaf
