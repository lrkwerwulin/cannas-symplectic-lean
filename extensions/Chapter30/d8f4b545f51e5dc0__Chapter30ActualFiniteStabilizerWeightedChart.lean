import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-! An actual finite-stabilizer chart is prepared by a literal
finite average. The weights are the true inverse action jets;
no compact-group linearization, supplied representation, or Haar
replay is required for these identities. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000
noncomputable section
open Set Function Topology
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Smooth.Ch30FiniteStabilizerChart

variable {G E M : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
local notation "IE" => 𝓘(ℝ,E)

/-- The actual derivative at the point fixed by this subgroup. -/
def actualStabilizerNativeJet (p : M) (a : (MulAction.stabilizer G p)) : E→L[ℝ]E :=
  mfderiv IE IE (fun x : M => a.val • x) p

theorem actual_stabilizer_jet_one (p : M) :
    actualStabilizerNativeJet (G:=G) (E:=E) p 1=ContinuousLinearMap.id ℝ E := by
  have h : (fun x : M => (1:(MulAction.stabilizer G p)).val • x)=id := funext fun x=>one_smul G x
  exact (mfderiv_congr (I:=IE) (I':=IE) (x:=p) h).trans (mfderiv_id (I:=IE))

theorem actual_stabilizer_jet_mul (p : M)
    (hs : ∀ a : (MulAction.stabilizer G p), ContMDiff IE IE ∞ (fun x : M => a.val • x)) (a b : (MulAction.stabilizer G p)) :
    actualStabilizerNativeJet (E:=E) p (a*b)=
      (actualStabilizerNativeJet p a).comp (actualStabilizerNativeJet p b) := by
  have he : (fun x : M => (a*b).val • x)=(fun x : M => a.val • x) ∘ (fun x : M => b.val • x) :=
    funext fun x => mul_smul a.val b.val x
  have hb : b.val • p=p := b.property
  let l : M→M := fun x=>a.val • x
  let m : M→M := fun x=>b.val • x
  have hL : MDifferentiableAt IE IE l (m p) := (hs a).mdifferentiableAt (by simp)
  have hM : MDifferentiableAt IE IE m p := (hs b).mdifferentiableAt (by simp)
  have hL' : (mfderiv IE IE l (m p) : E→L[ℝ]E)=mfderiv IE IE l p :=
    mfderiv_congr_point (I:=IE) (I':=IE) hb
  let B : (M→M)→E→L[ℝ]E := fun v => mfderiv IE IE v p
  have he' : B (fun x : M=>(a*b).val • x)=B (l ∘ m) := congrArg B he
  change (mfderiv IE IE (fun x : M=>(a*b).val • x) p : E→L[ℝ]E)=_
  calc
    (mfderiv IE IE (fun x : M=>(a*b).val • x) p : E→L[ℝ]E) = (mfderiv IE IE (l ∘ m) p : E→L[ℝ]E) := he'
    _ = (mfderiv IE IE l (m p) : E→L[ℝ]E).comp (mfderiv IE IE m p) := mfderiv_comp p hL hM
    _ = _ := congrArg (fun A : E→L[ℝ]E => A.comp (mfderiv IE IE m p)) hL' 

variable (p : M) [Fintype (MulAction.stabilizer G p)]

/-- Normalized, inverse-jet weighted finite average in the original
native chart, translated by its value at the center. -/
def actualFiniteStabilizerWeightedChart (x : M) : E :=
  (Fintype.card (MulAction.stabilizer G p):ℝ)⁻¹ • ∑ a : (MulAction.stabilizer G p),
    actualStabilizerNativeJet p a⁻¹ (extChartAt IE p (a.val • x)-extChartAt IE p p)

theorem actual_finite_stabilizer_weighted_chart_center :
    actualFiniteStabilizerWeightedChart (G:=G) (E:=E) p p=0 := by
  unfold actualFiniteStabilizerWeightedChart
  have h (a : (MulAction.stabilizer G p)) : a.val • p=p := a.property
  simp only [h,sub_self,map_zero,Finset.sum_const_zero,smul_zero]

theorem actual_finite_stabilizer_weighted_chart_equivariant
    (hs : ∀ a : (MulAction.stabilizer G p), ContMDiff IE IE ∞ (fun x : M => a.val • x)) (a : (MulAction.stabilizer G p)) (x : M) :
    actualFiniteStabilizerWeightedChart (G:=G) (E:=E) p (a.val • x)=
      actualStabilizerNativeJet p a (actualFiniteStabilizerWeightedChart (G:=G) p x) := by
  classical
  let c : M→E := fun y=>extChartAt IE p y-extChartAt IE p p
  let J : (MulAction.stabilizer G p)→E→L[ℝ]E := actualStabilizerNativeJet p
  let T : (MulAction.stabilizer G p)→E := fun b=>J b⁻¹ (c (b.val • (a.val • x)))
  change (Fintype.card (MulAction.stabilizer G p):ℝ)⁻¹ • ∑ b : (MulAction.stabilizer G p),T b=
    J a ((Fintype.card (MulAction.stabilizer G p):ℝ)⁻¹ • ∑ b : (MulAction.stabilizer G p),J b⁻¹ (c (b.val • x)))
  rw [map_smul,map_sum]
  congr 1
  rw [←Equiv.sum_comp (Equiv.mulRight a⁻¹) T]
  apply Finset.sum_congr rfl
  intro b _
  change J (b*a⁻¹)⁻¹ (c ((b*a⁻¹).val • (a.val • x)))=J a (J b⁻¹ (c (b.val • x)))
  have h : (b*a⁻¹).val • (a.val • x)=b.val • x := by
    rw [←mul_smul,show (b*a⁻¹).val*a.val=b.val from congrArg Subtype.val (inv_mul_cancel_right b a)]
  rw [h,mul_inv_rev,inv_inv]
  change actualStabilizerNativeJet p (a*b⁻¹) _=_
  rw [actual_stabilizer_jet_mul p hs]
  rfl

def actualFiniteStabilizerWeightedDomain : Set M :=
  ⋂ a : (MulAction.stabilizer G p),(fun x : M=>a.val • x) ⁻¹' (extChartAt IE p).source

omit [Fintype (MulAction.stabilizer G p)] in
theorem actual_finite_stabilizer_weighted_domain_open [Finite (MulAction.stabilizer G p)]
    (hs : ∀ a : (MulAction.stabilizer G p), ContMDiff IE IE ∞ (fun x : M => a.val • x)) :
    IsOpen (actualFiniteStabilizerWeightedDomain (G:=G) (E:=E) p) :=
  isOpen_iInter_of_finite (fun a => (isOpen_extChartAt_source p).preimage (hs a).continuous)

omit [Fintype (MulAction.stabilizer G p)] in
theorem actual_finite_stabilizer_weighted_domain_center :
    p∈actualFiniteStabilizerWeightedDomain (G:=G) (E:=E) p := by
  refine mem_iInter.mpr fun a=>?_
  change a.val • p∈(extChartAt IE p).source
  rw [show a.val • p=p from a.property]
  exact mem_extChartAt_source p

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem actual_finite_stabilizer_weighted_chart_smooth
    (hs : ∀ a : (MulAction.stabilizer G p), ContMDiff IE IE ∞ (fun x : M => a.val • x)) :
    ContMDiffOn IE IE ∞ (actualFiniteStabilizerWeightedChart (G:=G) (E:=E) p)
      (actualFiniteStabilizerWeightedDomain (G:=G) (E:=E) p) := by
  let c := extChartAt IE p
  let V := actualFiniteStabilizerWeightedDomain (G:=G) (E:=E) p
  have hc : ContMDiffOn IE IE ∞ c c.source := by
    change ContMDiffOn IE IE ∞ (extChartAt IE p) (extChartAt IE p).source
    rw [extChartAt_source]
    exact contMDiffOn_extChartAt (I:=IE) (x:=p)
  have ht (a : (MulAction.stabilizer G p)) : ContMDiffOn IE IE ∞
      (fun x : M => actualStabilizerNativeJet p a⁻¹ (c (a.val • x)-c p)) V := by
    have hca : ContMDiffOn IE IE ∞ (fun x : M => c (a.val • x)) V :=
      hc.comp (hs a).contMDiffOn (fun _ hx=>mem_iInter.mp hx a)
    have hsub := hca.sub_const (c p)
    exact (actualStabilizerNativeJet p a⁻¹).contDiff.contMDiff.comp_contMDiffOn hsub
  have hsum : ContMDiffOn IE IE ∞ (fun x => ∑ a : (MulAction.stabilizer G p),
      actualStabilizerNativeJet p a⁻¹ (c (a.val • x)-c p)) V :=
    contMDiffOn_finsetSum (fun a _=>ht a)
  let A : E→L[ℝ]E := (Fintype.card (MulAction.stabilizer G p):ℝ)⁻¹ • ContinuousLinearMap.id ℝ E
  exact A.contDiff.contMDiff.comp_contMDiffOn hsum

theorem actual_finite_stabilizer_weighted_chart_identity_jet
    (hs : ∀ a : (MulAction.stabilizer G p), ContMDiff IE IE ∞ (fun x : M => a.val • x)) :
    HasMFDerivAt IE IE (actualFiniteStabilizerWeightedChart (G:=G) (E:=E) p) p (ContinuousLinearMap.id ℝ E) := by
  let c := extChartAt IE p
  let J : (MulAction.stabilizer G p)→E→L[ℝ]E := actualStabilizerNativeJet p
  let f (a : (MulAction.stabilizer G p)) (x : M) := J a⁻¹ (c (a.val • x)-c p)
  have hc : HasMFDerivAt IE IE c p (ContinuousLinearMap.id ℝ E) :=
    (mfderiv_extChartAt_self (I:=IE) (x:=p)) ▸
      ((contMDiffAt_extChartAt (I:=IE) (x:=p) (n:=∞)).mdifferentiableAt (by simp)).hasMFDerivAt
  have hf (a : (MulAction.stabilizer G p)) : HasMFDerivAt IE IE (f a) p (ContinuousLinearMap.id ℝ E) := by
    have hA : HasMFDerivAt IE IE (fun x : M=>a.val • x) p (J a) :=
      ((hs a).mdifferentiableAt (by simp)).hasMFDerivAt
    have hcA : HasMFDerivAt IE IE c (a.val • p) (ContinuousLinearMap.id ℝ E) := by
      rwa [show a.val • p=p from a.property]
    have hC := hcA.comp p hA
    have h0 : HasMFDerivAt IE IE (fun _ : M=>c p) p (0:E→L[ℝ]E) := hasMFDerivAt_const ..
    have hD := hC.sub h0
    have hF := (J a⁻¹).hasFDerivAt.hasMFDerivAt.comp p hD
    have hid : (J a⁻¹).comp (J a)=ContinuousLinearMap.id ℝ E := by
      change (actualStabilizerNativeJet p a⁻¹).comp (actualStabilizerNativeJet p a)=_
      rw [←actual_stabilizer_jet_mul p hs,inv_mul_cancel,actual_stabilizer_jet_one (G:=G)]
    have hs' : HasMFDerivAt IE IE (f a) p ((J a⁻¹).comp ((ContinuousLinearMap.id ℝ E).comp (J a)-0)) := hF
    rwa [ContinuousLinearMap.id_comp,sub_zero,hid] at hs'
  have hSum (t : Finset (MulAction.stabilizer G p)) :
      HasMFDerivAt IE IE (fun x=>∑ a ∈ t,f a x) p (∑ _a ∈ t,ContinuousLinearMap.id ℝ E) := by
    classical
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hasMFDerivAt_const ..
    | insert a t ha ih =>
      have hEq : (fun x=>∑ b ∈ insert a t,f b x)=f a+(fun x=>∑ b ∈ t,f b x) := by
        funext x
        change (∑ b ∈ insert a t,f b x)=f a x+∑ b ∈ t,f b x
        exact Finset.sum_insert ha
      rw [hEq,Finset.sum_insert ha]
      exact (hf a).add ih
  have hS := (hSum Finset.univ).const_smul (Fintype.card (MulAction.stabilizer G p):ℝ)⁻¹
  have hn : (Fintype.card (MulAction.stabilizer G p):ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hL : (Fintype.card (MulAction.stabilizer G p):ℝ)⁻¹ • (∑ _a : (MulAction.stabilizer G p),ContinuousLinearMap.id ℝ E)=
      ContinuousLinearMap.id ℝ E := by
    rw [Finset.sum_const,Finset.card_univ,←Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ hn,one_smul]
  rw [hL] at hS
  exact hS

#print axioms actual_stabilizer_jet_one
#print axioms actual_stabilizer_jet_mul
#print axioms actual_finite_stabilizer_weighted_chart_center
#print axioms actual_finite_stabilizer_weighted_chart_equivariant
#print axioms actual_finite_stabilizer_weighted_domain_open
#print axioms actual_finite_stabilizer_weighted_domain_center
#print axioms actual_finite_stabilizer_weighted_chart_smooth
#print axioms actual_finite_stabilizer_weighted_chart_identity_jet
end CannasHarness.Smooth.Ch30FiniteStabilizerChart
