import CannasHarness.Chapter30ActualFiniteNativeTransverseSlice

/-! The literal orbit product through the derived finite transverse
slice has an invertible derivative at the actual original orbit
center. The smooth center germ is constructed by native IFT. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30FiniteStabilizerChart
open Ch30NativeOpenInverse

variable {G D E M : Type*} [CommGroup G] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction G M]
local notation "ID" => 𝓘(ℝ,D)
local notation "IE" => 𝓘(ℝ,E)

theorem actual_native_action_center_derivative
    (p : M) (ha : ContMDiff ((ID).prod (IE)) IE ∞ (fun x : G×M=>x.1 • x.2)) :
    let d : D×E→L[ℝ]E := mfderiv ((ID).prod (IE)) IE (fun x : G×M=>x.1 • x.2) (1,p)
    ∀ (u : D) (v : E),d (u,v)=actualNativeOrbitJet (G:=G) (D:=D) (E:=E) p u+v := by
  let a : G×M→M := fun x=>x.1 • x.2
  let J : D×E→L[ℝ]E := mfderiv ((ID).prod (IE)) IE a (1,p)
  let L : D→L[ℝ]E := actualNativeOrbitJet (G:=G) (D:=D) p
  have hD : HasMFDerivAt ((ID).prod (IE)) IE a (1,p) J :=
    (ha.mdifferentiableAt (by simp)).hasMFDerivAt
  have hG : HasMFDerivAt ID ((ID).prod (IE)) (fun g : G=>(g,p)) (1:G)
      ((ContinuousLinearMap.id ℝ D).prod (0:D→L[ℝ]E)) :=
    (hasMFDerivAt_id (I:=ID) (1:G)).prodMk (hasMFDerivAt_const ..)
  have hM : HasMFDerivAt IE ((ID).prod (IE)) (fun x : M=>((1:G),x)) p
      ((0:E→L[ℝ]D).prod (ContinuousLinearMap.id ℝ E)) :=
    (hasMFDerivAt_const ..).prodMk (hasMFDerivAt_id (I:=IE) p)
  have hJet : HasMFDerivAt ID IE (fun g : G=>g • p) (1:G)
      (J.comp ((ContinuousLinearMap.id ℝ D).prod (0:D→L[ℝ]E))) := hD.comp (1:G) hG
  have hdG : L=J.comp ((ContinuousLinearMap.id ℝ D).prod (0:D→L[ℝ]E)) := hJet.mfderiv
  have hdM : ContinuousLinearMap.id ℝ E=J.comp ((0:E→L[ℝ]D).prod (ContinuousLinearMap.id ℝ E)) := by
    have h := hD.comp p hM
    have he : (id : M→M)=a ∘ (fun x : M=>((1:G),x)) :=
      funext fun x=>(one_smul G x).symm
    have hd := h.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq he)
    exact (mfderiv_id (I:=IE)).symm.trans hd.mfderiv
  change ∀ (u : D) (v : E), J (u,v)=L u+v
  intro u v
  have hG' : J (u,0)=L u := (DFunLike.congr_fun hdG u).symm
  have hM' : J (0,v)=v := (DFunLike.congr_fun hdM v).symm
  change J (u,v)=L u+v
  calc
    J (u,v)=J ((u,0)+(0,v)) := by simp
    _=L u+v := by rw [map_add,hG',hM']

namespace ActualFiniteNativeTransverseData
variable {p : M} (A : ActualFiniteNativeTransverseData (G:=G) (D:=D) (E:=E) p)
local notation "IK" => 𝓘(ℝ,A.normal)
local notation "IX" => 𝓘(ℝ,D×A.normal)

instance actualNativeOrbitSliceProductChart : ChartedSpace (D×A.normal) (G×A.slice) :=
  prodChartedSpace D G A.normal A.slice

def orbitProduct (x : G×A.slice) : M := x.1 • A.inclusion x.2

theorem orbitProduct_smooth
    (ha : ContMDiff ((ID).prod (IE)) IE ∞ (fun x : G×M=>x.1 • x.2)) :
    ContMDiff IX IE ∞ A.orbitProduct := by
  rw [modelWithCornersSelf_prod]
  exact ha.comp (contMDiff_fst.prodMk (A.inclusion_smooth.comp contMDiff_snd))

variable [FiniteDimensional ℝ E]

theorem actual_native_orbitProduct_invertible_jet
    (ha : ContMDiff ((ID).prod (IE)) IE ∞ (fun x : G×M=>x.1 • x.2)) :
    HasMFDerivAt IX IE A.orbitProduct ((1:G),A.origin)
      (actualOrbitKernelProductLinearEquiv (actualNativeOrbitJet (G:=G) (D:=D) p)
        A.projection A.left_inverse).toContinuousLinearMap := by
  let x : G×A.slice := (1,A.origin)
  let a : G×M→M := fun q=>q.1 • q.2
  let w : G×A.slice→G×M := fun q=>(q.1,A.inclusion q.2)
  let J : D×E→L[ℝ]E := mfderiv ((ID).prod (IE)) IE a (1,p)
  let V : D×A.normal→L[ℝ](D×E) := (ContinuousLinearMap.fst ℝ D A.normal).prod
    ((A.normal.subtypeL).comp (ContinuousLinearMap.snd ℝ D A.normal))
  have hw : w x=(1,p) := Prod.ext rfl A.inclusion_origin
  have hD : HasMFDerivAt ((ID).prod (IE)) IE a (w x) J := by
    rw [hw]
    exact (ha.mdifferentiableAt (by simp)).hasMFDerivAt
  have hS₀ : HasMFDerivAt IK IE (A.inclusion : A.slice→M) x.2 A.normal.subtypeL :=
    A.inclusion_has_native_derivative
  have hS₁ : HasMFDerivAt ((ID).prod (IK)) IK (Prod.snd : G×A.slice→A.slice) x
      (ContinuousLinearMap.snd ℝ D A.normal) := hasMFDerivAt_snd (I:=ID) (I':=IK) x
  have hS : HasMFDerivAt ((ID).prod (IK)) IE (fun q : G×A.slice=>A.inclusion q.2) x
      ((A.normal.subtypeL).comp (ContinuousLinearMap.snd ℝ D A.normal)) := hS₀.comp x hS₁
  have hW : HasMFDerivAt ((ID).prod (IK)) ((ID).prod (IE)) w x V :=
    (hasMFDerivAt_fst (I:=ID) (I':=IK) x).prodMk hS
  have h := hD.comp x hW
  let T := actualOrbitKernelProductLinearEquiv (actualNativeOrbitJet (G:=G) (D:=D) p)
    A.projection A.left_inverse
  have hJ : J.comp V=T.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    rintro ⟨u,v⟩
    change J (u,(v:E))=T (u,v)
    rw [show J (u,(v:E))=actualNativeOrbitJet (G:=G) (D:=D) (E:=E) p u+(v:E) from actual_native_action_center_derivative p ha u v]
    exact (actual_orbit_kernel_product_linear_equiv_apply (actualNativeOrbitJet (G:=G) (D:=D) (E:=E) p) A.projection A.left_inverse (u,v)).symm
  rw [modelWithCornersSelf_prod]
  exact h.congr_mfderiv hJ

/-- The needed genuine center product germ: input is the already
constructed native transverse data, not an assumed product chart. -/
theorem exists_actual_native_finite_orbit_product_germ [FiniteDimensional ℝ D]
    [IsManifold ID ∞ G] [IsManifold IE ∞ M]
    (ha : ContMDiff ((ID).prod (IE)) IE ∞ (fun x : G×M=>x.1 • x.2)) :
    ∃ C : PartialDiffeomorph IX IE (G×A.slice) M ∞,
      ((1:G),A.origin)∈C.source ∧ EqOn A.orbitProduct C C.source := by
  letI : CompleteSpace (D×A.normal) := FiniteDimensional.complete ℝ _
  letI : IsManifold IK ∞ A.slice := IsManifold.mk' IK ∞ A.slice
  letI : IsManifold IX ∞ (G×A.slice) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod (I:=ID) (I':=IK) G A.slice
  let T := actualOrbitKernelProductLinearEquiv (actualNativeOrbitJet (G:=G) (D:=D) p)
    A.projection A.left_inverse
  obtain ⟨C,hC,_,hEq⟩ := exists_actual_native_open_partial_inverse A.orbitProduct
    isOpen_univ (mem_univ ((1:G),A.origin)) (A.orbitProduct_smooth ha).contMDiffOn
    T (A.actual_native_orbitProduct_invertible_jet ha)
  exact ⟨C,hC,hEq.symm⟩
end ActualFiniteNativeTransverseData

#print axioms actual_native_action_center_derivative
#print axioms ActualFiniteNativeTransverseData.orbitProduct_smooth
#print axioms ActualFiniteNativeTransverseData.actual_native_orbitProduct_invertible_jet
#print axioms ActualFiniteNativeTransverseData.exists_actual_native_finite_orbit_product_germ
end CannasHarness.Smooth.Ch30FiniteStabilizerChart
