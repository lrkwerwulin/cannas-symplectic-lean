import CannasHarness.Chapter30ActualFiniteStabilizerNativeChart
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! A true stabilizer-invariant complement to the derivative of
the original abelian-group orbit. Finite averaging acts on a
left inverse, not on a supplied transverse manifold. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch30FiniteStabilizerChart

variable {G D E M : Type*} [CommGroup G] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
local notation "IE" => 𝓘(ℝ,E)
local notation "ID" => 𝓘(ℝ,D)

def actualNativeOrbitJet (p : M) : D→L[ℝ]E :=
  mfderiv ID IE (fun g : G=>g • p) (1:G)

theorem actual_stabilizer_fixes_true_orbit_jet
    (p : M) (ha : ContMDiff ((ID).prod (IE)) IE ∞ (fun q : G×M=>q.1 • q.2))
    (a : MulAction.stabilizer G p) :
    (actualStabilizerNativeJet (E:=E) p a).comp (actualNativeOrbitJet (G:=G) (D:=D) p) =
      actualNativeOrbitJet (G:=G) (D:=D) p := by
  let f : G→M := fun g=>g • p
  let g : M→M := fun x=>a.val • x
  let L : D→L[ℝ]E := actualNativeOrbitJet (G:=G) (D:=D) p
  let Df : (G→M)→D→L[ℝ]E := fun t=>mfderiv ID IE t (1:G)
  have hf : ContMDiff ID IE ∞ f := ha.comp (contMDiff_id.prodMk contMDiff_const)
  have hg : ContMDiff IE IE ∞ g := ha.comp (contMDiff_const.prodMk contMDiff_id)
  have h1 : f (1:G)=p := one_smul G p
  have he : g ∘ f=f := by
    funext t
    change a.val • (t • p)=t • p
    rw [←mul_smul,mul_comm,mul_smul,show a.val • p=p from a.property]
  have hd := mfderiv_comp (1:G) (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))
  have hd' : Df (g ∘ f)=(mfderiv IE IE g (f (1:G)) : E→L[ℝ]E).comp L := hd
  let B : E→L[ℝ]E := mfderiv IE IE g (f (1:G))
  have ht : B=actualStabilizerNativeJet (E:=E) p a :=
    mfderiv_congr_point (I:=IE) (I':=IE) (f:=g) h1
  have hAB : Df (g ∘ f)=B.comp L := hd'
  exact (congrArg (fun A : E→L[ℝ]E=>A.comp L) ht).symm.trans (hAB.symm.trans (congrArg Df he))

/-- Average an arbitrary continuous linear left inverse over the
true finite stabilizer. -/
def actualNativeAveragedOrbitProjection (p : M) [Fintype (MulAction.stabilizer G p)]
    (P : E→L[ℝ]D) : E→L[ℝ]D :=
  (Fintype.card (MulAction.stabilizer G p):ℝ)⁻¹ •
    ∑ a : MulAction.stabilizer G p,P.comp (actualStabilizerNativeJet p a)

omit [TopologicalSpace G] [ChartedSpace D G] in
theorem actual_averaged_orbit_projection_invariant
    (p : M) [Fintype (MulAction.stabilizer G p)]
    (hs : ∀ a : MulAction.stabilizer G p,ContMDiff IE IE ∞ (fun x : M=>a.val • x))
    (P : E→L[ℝ]D) (a : MulAction.stabilizer G p) :
    (actualNativeAveragedOrbitProjection (G:=G) p P).comp (actualStabilizerNativeJet p a)=
      actualNativeAveragedOrbitProjection (G:=G) p P := by
  unfold actualNativeAveragedOrbitProjection
  rw [ContinuousLinearMap.smul_comp,ContinuousLinearMap.finsetSum_comp]
  congr 1
  let b (a : MulAction.stabilizer G p) := P.comp (actualStabilizerNativeJet p a)
  have h : (∑ t : MulAction.stabilizer G p,(b t).comp (actualStabilizerNativeJet p a))=
      ∑ t : MulAction.stabilizer G p,b (t*a) := by
    apply Finset.sum_congr rfl
    intro t _
    change (P.comp (actualStabilizerNativeJet p t)).comp (actualStabilizerNativeJet p a)=
      P.comp (actualStabilizerNativeJet p (t*a))
    rw [actual_stabilizer_jet_mul p hs]
    rfl
  exact h.trans (Equiv.sum_comp (Equiv.mulRight a) b)

theorem actual_averaged_orbit_projection_left_inverse
    (p : M) [Fintype (MulAction.stabilizer G p)]
    (ha : ContMDiff ((ID).prod (IE)) IE ∞ (fun q : G×M=>q.1 • q.2))
    (P : E→L[ℝ]D) (hP : P.comp (actualNativeOrbitJet (G:=G) (D:=D) p)=ContinuousLinearMap.id ℝ D) :
    (actualNativeAveragedOrbitProjection (G:=G) p P).comp (actualNativeOrbitJet (G:=G) (D:=D) p)=
      ContinuousLinearMap.id ℝ D := by
  unfold actualNativeAveragedOrbitProjection
  rw [ContinuousLinearMap.smul_comp,ContinuousLinearMap.finsetSum_comp]
  have h (a : MulAction.stabilizer G p) :
      (P.comp (actualStabilizerNativeJet p a)).comp (actualNativeOrbitJet (G:=G) (D:=D) p)=
        ContinuousLinearMap.id ℝ D := by
    rw [ContinuousLinearMap.comp_assoc,actual_stabilizer_fixes_true_orbit_jet p ha,hP]
  have hn : (Fintype.card (MulAction.stabilizer G p):ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [h]
  rw [Finset.sum_const,Finset.card_univ,←Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hn,one_smul]

/-- Construct the actual invariant projection, including existence
of the unaveraged algebraic left inverse from injectivity. -/
theorem exists_actual_native_orbit_projection [FiniteDimensional ℝ E]
    (p : M) [Fintype (MulAction.stabilizer G p)]
    (ha : ContMDiff ((ID).prod (IE)) IE ∞ (fun q : G×M=>q.1 • q.2))
    (hInj : Injective (actualNativeOrbitJet (G:=G) (D:=D) (E:=E) p)) :
    ∃ P : E→L[ℝ]D, P.comp (actualNativeOrbitJet (G:=G) (D:=D) p)=ContinuousLinearMap.id ℝ D ∧
      ∀ a : MulAction.stabilizer G p,P.comp (actualStabilizerNativeJet p a)=P := by
  let L : D→L[ℝ]E := actualNativeOrbitJet (G:=G) (D:=D) p
  obtain ⟨f,hf⟩ := LinearMap.exists_leftInverse_of_injective L.toLinearMap
    (LinearMap.ker_eq_bot.mpr hInj)
  let P : E→L[ℝ]D := f.toContinuousLinearMap
  have hP : P.comp L=ContinuousLinearMap.id ℝ D := by
    ext x
    exact LinearMap.congr_fun hf x
  refine ⟨actualNativeAveragedOrbitProjection (G:=G) p P,actual_averaged_orbit_projection_left_inverse p ha P hP,
    fun a=>actual_averaged_orbit_projection_invariant p (fun b=>ha.comp (contMDiff_const.prodMk contMDiff_id)) P a⟩

section LinearSplit
variable [FiniteDimensional ℝ E]

/-- Explicit actual inverse decomposition: the first coordinate
is the actual projection and the second is its kernel remainder. -/
def actualOrbitKernelProductLinearEquiv (L : D→L[ℝ]E) (P : E→L[ℝ]D)
    (hP : P.comp L=ContinuousLinearMap.id ℝ D) :
    (D×LinearMap.ker P.toLinearMap) ≃L[ℝ] E := by
  let K := LinearMap.ker P.toLinearMap
  let F : D×K→ₗ[ℝ]E := L.toLinearMap.coprod K.subtype
  let hL (x : D) : P (L x)=x := DFunLike.congr_fun hP x
  have hK (x : K) : P (x:E)=0 := x.property
  have hIn : Injective F := by
    rintro ⟨x,u⟩ ⟨y,v⟩ hxy
    change L x+(u:E)=L y+(v:E) at hxy
    have hxy' := congrArg (fun e : E=>P e) hxy
    rw [map_add,hL,hK,add_zero,map_add,hL,hK,add_zero] at hxy'
    subst y
    exact Prod.ext rfl (Subtype.ext (add_left_cancel hxy))
  have hSur : Surjective F := by
    intro u
    have hku : P (u-L (P u))=0 := by rw [map_sub,hL,sub_self]
    refine ⟨(P u,⟨u-L (P u),hku⟩),?_⟩
    change L (P u)+(u-L (P u))=u
    rw [add_comm,sub_add_cancel]
  let e := LinearEquiv.ofBijective F ⟨hIn,hSur⟩
  letI : FiniteDimensional ℝ (D×K) := FiniteDimensional.of_injective F hIn
  exact e.toContinuousLinearEquiv

theorem actual_orbit_kernel_product_linear_equiv_apply (L : D→L[ℝ]E) (P : E→L[ℝ]D)
    (hP : P.comp L=ContinuousLinearMap.id ℝ D) (v : D×LinearMap.ker P.toLinearMap) :
    actualOrbitKernelProductLinearEquiv L P hP v=L v.1+(v.2:E) := rfl

theorem actual_orbit_kernel_product_inverse_fst (L : D→L[ℝ]E) (P : E→L[ℝ]D)
    (hP : P.comp L=ContinuousLinearMap.id ℝ D) (x : E) :
    ((actualOrbitKernelProductLinearEquiv L P hP).symm x).1=P x := by
  let e := actualOrbitKernelProductLinearEquiv L P hP
  have h := congrArg (fun y : E=>P y) (e.apply_symm_apply x)
  have hk : P ((e.symm x).2:E)=0 := (e.symm x).2.property
  have hL : P (L (e.symm x).1)=(e.symm x).1 := DFunLike.congr_fun hP _
  change P (actualOrbitKernelProductLinearEquiv L P hP (e.symm x))=P x at h
  rwa [actual_orbit_kernel_product_linear_equiv_apply,map_add,hL,hk,add_zero] at h
end LinearSplit

#print axioms actual_stabilizer_fixes_true_orbit_jet
#print axioms actual_averaged_orbit_projection_invariant
#print axioms actual_averaged_orbit_projection_left_inverse
#print axioms exists_actual_native_orbit_projection
#print axioms actual_orbit_kernel_product_linear_equiv_apply
#print axioms actual_orbit_kernel_product_inverse_fst
end CannasHarness.Smooth.Ch30FiniteStabilizerChart
