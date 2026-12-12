import CannasHarness.Chapter28ActualNormedSymplecticSlice
import CannasHarness.Chapter28CanonicalTransverseMomentum
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open LinearMap (BilinForm)
namespace CannasHarness.Chapter28ActualMarkedSymplecticFiber
open CannasHarness.Chapter28CanonicalOrbitCotangentFiber
open CannasHarness.Chapter28CanonicalTransverseMomentum

section MarkedFiber
variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable (O : D→L[ℝ]E) (hO : Injective O) (B : BilinForm ℝ E) (hn : B.Nondegenerate)
  (W T : Submodule ℝ E)
local notation "U" => (O.toLinearMap.range)

/-- The actual injective marked Lie directions identify the literal
orbit range; not a chosen dimension-matched basis. -/
def actualMarkedOrbitRangeEquiv : D ≃ₗ[ℝ] U :=
  LinearEquiv.ofBijective O.toLinearMap.rangeRestrict
    ⟨fun _ _ eq↦hO (congrArg Subtype.val eq),O.toLinearMap.surjective_rangeRestrict⟩

/-- Exact signed dual coordinate on the chosen orbit-transverse dual
subspace, with its true real continuous dual target. -/
def actualMarkedCotangentEquiv (hCompl : IsCompl T (B.orthogonal U)) : T ≃L[ℝ] (D→L[ℝ]ℝ) := by
  let e : D ≃ₗ[ℝ] U := actualMarkedOrbitRangeEquiv O hO
  let P : T ≃ₗ[ℝ] Module.Dual ℝ U := transverseDual B hn U T hCompl
  let Q : Module.Dual ℝ U ≃ₗ[ℝ] Module.Dual ℝ D := e.dualMap
  let R : Module.Dual ℝ D ≃ₗ[ℝ] (D→L[ℝ]ℝ) := LinearMap.toContinuousLinearMap
  let f : T ≃ₗ[ℝ] (D→L[ℝ]ℝ) := (P.trans Q).trans R
  exact LinearEquiv.toContinuousLinearEquiv (𝕜:=ℝ) (E:=T) (F:=D→L[ℝ]ℝ) f

theorem actualMarkedCotangentEquiv_apply (hT : IsCompl T (B.orthogonal U)) (t : T) (u : D) :
    actualMarkedCotangentEquiv O hO B hn T hT t u=B (O u) t.val := rfl

/-- Same positive Hamiltonian convention as the original annihilator
coordinate, restricted to the true marked complementary directions. -/
theorem actualMarkedCotangentEquiv_eq_transverseMomentum (hT : IsCompl T (B.orthogonal U)) (t : T) :
    (actualMarkedCotangentEquiv O hO B hn T hT t).toLinearMap=
      transverseMomentum B hn O.toLinearMap T hT t := rfl

/-- An actual pair in the two chosen complementary subspaces maps to
its literal sum in their original submodule. -/
def actualTransverseSumEquiv (hDis : Disjoint T W) : (T×W)≃L[ℝ](T⊔W : Submodule ℝ E) := by
  let F := T.subtype.coprod W.subtype
  let G : (T×W)→ₗ[ℝ](T⊔W : Submodule ℝ E) := F.codRestrict _ (fun p↦by
    change p.1.val+p.2.val∈T⊔W
    exact Submodule.add_mem_sup p.1.property p.2.property)
  have hF : Injective F := by
    apply LinearMap.ker_eq_bot.mp
    have h₁ : T.subtype.ker=⊥ := LinearMap.ker_eq_bot.mpr Subtype.val_injective
    have h₂ : W.subtype.ker=⊥ := LinearMap.ker_eq_bot.mpr Subtype.val_injective
    have h₃ : Disjoint T.subtype.range W.subtype.range := by simpa only [Submodule.range_subtype] using hDis
    change (T.subtype.coprod W.subtype).ker=⊥
    rw [LinearMap.ker_coprod_of_disjoint_range _ _ h₃,h₁,h₂,Submodule.prod_bot]
  have hG : Bijective G := by
    constructor
    · intro a b e
      exact hF (congrArg Subtype.val e)
    · intro x
      obtain ⟨t,ht,w,hw,he⟩ := Submodule.mem_sup.mp x.property
      exact ⟨(⟨t,ht⟩,⟨w,hw⟩),Subtype.ext he⟩
  exact (LinearEquiv.ofBijective G hG).toContinuousLinearEquiv

theorem actualTransverseSumEquiv_value (hDis : Disjoint T W) (x : T×W) :
    (actualTransverseSumEquiv W T hDis x).val=x.1.val+x.2.val := rfl

/-- Marked transverse cotangent-plus-slice coordinates as a genuine
continuous linear change of the exact original Bochner parameter. -/
def actualMarkedFiberEquiv (hCompl : IsCompl T (B.orthogonal U)) (hDis : Disjoint T W) :
    ((D→L[ℝ]ℝ)×W)≃L[ℝ](T⊔W : Submodule ℝ E) := by
  let P : T ≃L[ℝ] (D→L[ℝ]ℝ) := actualMarkedCotangentEquiv O hO B hn T hCompl
  let G : ((D→L[ℝ]ℝ)×W)≃L[ℝ](T×W) := P.symm.prodCongr (ContinuousLinearEquiv.refl ℝ W)
  let F : (T×W)≃L[ℝ](T⊔W : Submodule ℝ E) := actualTransverseSumEquiv W T hDis
  exact G.trans F

theorem actualMarkedFiberEquiv_value (hT : IsCompl T (B.orthogonal U)) (hDis : Disjoint T W) (p : (D→L[ℝ]ℝ)×W) :
    (actualMarkedFiberEquiv O hO B hn W T hT hDis p).val=
      ((actualMarkedCotangentEquiv O hO B hn T hT).symm p.1).val+p.2.val := rfl

/-- TRUE full signed pairing, including original marked orbit-tangent,
dual and transverse slice directions. The pairing is measured after
the actual marked coordinate change, at the original tangent point. -/
theorem actualMarkedFiber_signed_pairing (hT : IsCompl T (B.orthogonal U))
    (ha : B.IsAlt) (hUW : U⊔W=B.orthogonal U) (hUWd : Disjoint U W)
    (hTT : T≤B.orthogonal T) (hTW : T≤B.orthogonal W) (hDis : Disjoint T W)
    (u v : D) (p q : (D→L[ℝ]ℝ)×W) :
    B (O u+(actualMarkedFiberEquiv O hO B hn W T hT hDis p).val)
      (O v+(actualMarkedFiberEquiv O hO B hn W T hT hDis q).val)=
      q.1 u-p.1 v+B p.2.val q.2.val := by
  let P := actualMarkedCotangentEquiv O hO B hn T hT
  let Z := transverseDual B hn U T hT
  let x : (U×Module.Dual ℝ U)×W := ((O.toLinearMap.rangeRestrict u,Z (P.symm p.1)),p.2)
  let y : (U×Module.Dual ℝ U)×W := ((O.toLinearMap.rangeRestrict v,Z (P.symm q.1)),q.2)
  let F := canonicalTangentEquiv B hn U W T hUW hUWd hT
  have hx : F x=O u+(actualMarkedFiberEquiv O hO B hn W T hT hDis p).val := by
    change O u+(Z.symm (Z (P.symm p.1))).val+p.2.val=O u+_
    rw [Z.symm_apply_apply,actualMarkedFiberEquiv_value,add_assoc]
  have hy : F y=O v+(actualMarkedFiberEquiv O hO B hn W T hT hDis q).val := by
    change O v+(Z.symm (Z (P.symm q.1))).val+q.2.val=O v+_
    rw [Z.symm_apply_apply,actualMarkedFiberEquiv_value,add_assoc]
  have hp : x.1.2 y.1.1=p.1 v :=
    congrArg (fun f : D→L[ℝ]ℝ↦f v) (P.apply_symm_apply p.1)
  have hq : y.1.2 x.1.1=q.1 u :=
    congrArg (fun f : D→L[ℝ]ℝ↦f u) (P.apply_symm_apply q.1)
  have h := canonicalTangentEquiv_pairing B ha hn U W T hUW hUWd hT hTT hTW x y
  change B (F x) (F y)=y.1.2 x.1.1-x.1.2 y.1.1+B p.2.val q.2.val at h
  rwa [hx,hy,hp,hq] at h

end MarkedFiber
end CannasHarness.Chapter28ActualMarkedSymplecticFiber
