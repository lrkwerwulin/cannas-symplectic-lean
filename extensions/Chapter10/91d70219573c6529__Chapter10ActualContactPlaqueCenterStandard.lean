import CannasHarness.Chapter10ActualContactPlaqueSymplectic
import CannasHarness.Chapter10ActualStandardContactPfaff
import CannasHarness.Receipt_7ff2f9ce43d21e26

/-! The actual Reeb plaque is put into the original symplectic
linear coordinates at its actual centre. This uses the exact old
alternating-form basis theorem, not the old nonlinear 8.1 closure
or assumed Darboux coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology Module Metric
open scoped ContDiff Manifold BigOperators

namespace CannasHarness.Smooth.Ch10ActualContactPlaqueCenterStandard
open Ch10ActualContactPlaqueSymplectic Ch10ActualContactPfaffProduct Ch10ActualContactReebFlowbox
open Ch10ActualOriginalContactReebChart Ch10ActualContactReebFlow
open Ch10ActualStandardContactPfaff Ch30ActualCircleCoupling

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

theorem actual_model_standardizer_from_dimension (n : ℕ)
    (hdim : Module.finrank ℝ K = Module.finrank ℝ (DarbouxModel n))
    (A : K [⋀^Fin 2]→L[ℝ]ℝ) (hnd : actualNativeLeftNondegenerate A) :
    ∃ L : K≃L[ℝ]DarbouxModel n,∀ u v : K,A ![u,v]=standardFormValue (L u) (L v) := by
  classical
  let Ω : LinearMap.BilinForm ℝ K :=
    (ContinuousLinearMap.coeLM ℝ (M:=K) (N₃:=ℝ)).comp (nativePairContraction A)
  have hΩ (u v : K) : Ω u v=A ![u,v] := nativePairContraction_eval A u v
  have hSk (u v : K) : Ω u v= -Ω v u := nativePairContraction_swap A u v
  obtain ⟨k,m,b,hrad,hee,hff,hef⟩ := CannasHarness.standard_form Ω hSk
  have hk : k=0 := by
    by_contra hne
    let i : Fin k := ⟨0,Nat.pos_of_ne_zero hne⟩
    exact b.ne_zero _ (hnd _ (fun v=>(hΩ _ v).symm.trans (hrad i v)))
  subst k
  have hd : 2*n=2*m := by
    have h := hdim.symm.trans (Module.finrank_eq_card_basis b)
    simpa [DarbouxModel,Fintype.card_sum,two_mul] using h
  have hn : m=n := by omega
  subst m
  let ei : (Fin 0 ⊕ (Fin n⊕Fin n))≃(Fin n⊕Fin n) := Equiv.emptySum _ _
  let b₀ := b.reindex ei
  have hb (i : Fin n⊕Fin n) : b₀ i=b (.inr i) := by
    simp only [b₀,Module.Basis.reindex_apply]
    rfl
  have hEE (i j : Fin n) : Ω (b₀ (.inl i)) (b₀ (.inl j))=0 := by
    rw [hb,hb]
    exact hee i j
  have hFF (i j : Fin n) : Ω (b₀ (.inr i)) (b₀ (.inr j))=0 := by
    rw [hb,hb]
    exact hff i j
  have hEF (i j : Fin n) : Ω (b₀ (.inl i)) (b₀ (.inr j))=(if i=j then 1 else 0) := by
    rw [hb,hb]
    exact hef i j
  have hFE (i j : Fin n) : Ω (b₀ (.inr i)) (b₀ (.inl j))= -(if j=i then 1 else 0) := by
    rw [hSk,hEF]
  let le : K≃ₗ[ℝ]DarbouxModel n :=
    (b₀.equivFun.trans (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n) ℝ ℝ)).trans
      ((EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv.prodCongr
        (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv)
  let L : K≃L[ℝ]DarbouxModel n := le.toContinuousLinearEquiv
  have hL₁ (u : K) (i : Fin n) : (L u).1 i=b₀.repr u (.inl i) := rfl
  have hL₂ (u : K) (i : Fin n) : (L u).2 i=b₀.repr u (.inr i) := rfl
  refine ⟨L,?_⟩
  intro u v
  rw [←hΩ]
  change Ω u v=∑ i : Fin n, ((L u).1 i*(L v).2 i-(L v).1 i*(L u).2 i)
  simp_rw [hL₁,hL₂]
  conv_lhs => rw [←b₀.sum_repr u,←b₀.sum_repr v]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  simp only [Fintype.sum_sum_type,hEE,hFF,hEF,hFE,mul_zero,Finset.sum_const_zero,
    zero_add,add_zero,mul_ite,Finset.sum_ite_eq',Finset.mem_univ,if_true,mul_neg,Finset.sum_neg_distrib]
  simp only [mul_one,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [Finset.sum_sub_distrib]
  simp only [mul_comm,sub_eq_add_neg]
  ring

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (DarbouxModel n×ℝ) M]
  {H : ContactStructure (DarbouxModel n×ℝ) M} {p : M}
  {A : ActualOriginalContactReebChart H p}

def actualNormalizedContactPlaqueOne (P : ActualContactReebFlowGerm A)
    (L : ActualReebPlaque A≃L[ℝ]DarbouxModel n) (z : DarbouxModel n) :
    (DarbouxModel n [⋀^Fin 1]→L[ℝ]ℝ) :=
  (actualReebPlaqueOne P (L.symm z)).compContinuousLinearMap L.symm.toContinuousLinearMap

/-- The actual transverse contact one-form can be linearly
reparameterized, so it vanishes at the origin and its actual first
exterior jet there is the book's literal d(∑x_i dy_i). -/
theorem exists_actual_contact_plaque_center_standard
    {P : ActualContactReebFlowGerm A} (Q : ActualOriginalReebFlowbox P)
    {d : ℝ} (hd : 0<d)
    (hR : ball (0:ActualReebPlaque A) d×ˢIoo (-d) d⊆Q.chart.source) :
    ∃ L : ActualReebPlaque A≃L[ℝ]DarbouxModel n,
      (actualNormalizedContactPlaqueOne P L) 0=0 ∧
      extDeriv (actualNormalizedContactPlaqueOne P L) 0=extDeriv (actualStandardContactPlaqueOne n) 0 ∧
      ContDiffOn ℝ ∞ (actualNormalizedContactPlaqueOne P L)
        (L.symm ⁻¹' ball 0 d) ∧
      actualNativeLeftNondegenerate (extDeriv (actualStandardContactPlaqueOne n) 0) := by
  let β := actualReebPlaqueOne P
  let B := extDeriv β 0
  have hβ := actual_reeb_plaque_one_smooth Q hd hR
  obtain ⟨L,hL⟩ := actual_model_standardizer_from_dimension n
    (actual_reeb_plaque_dimension A) B (actual_reeb_plaque_origin_nondegenerate P)
  let a := actualNormalizedContactPlaqueOne P L
  have hz : a 0=0 := by
    change (β (L.symm 0)).compContinuousLinearMap L.symm.toContinuousLinearMap=0
    rw [map_zero,show β 0=0 from actual_reeb_plaque_origin_zero P]
    ext v
    rfl
  have hN : ContDiffOn ℝ ∞ a (L.symm ⁻¹' ball 0 d) := by
    let T := ContinuousAlternatingMap.compContinuousLinearMapCLM
      (ι:=Fin 1) (F:=ℝ) L.symm.toContinuousLinearMap
    exact T.contDiff.comp_contDiffOn (hβ.comp L.symm.contDiff.contDiffOn (fun _ h=>h))
  have hNd : actualNativeLeftNondegenerate (extDeriv (actualStandardContactPlaqueOne n) 0) := by
    intro u hu
    obtain ⟨w,rfl⟩ := L.surjective u
    have hw : w=0 := actual_reeb_plaque_origin_nondegenerate P w (fun v=>by
      exact (hL w v).trans ((actual_standard_contact_plaque_exterior 0 _ _).symm.trans (hu (L v))))
    rw [hw,map_zero]
  refine ⟨L,hz,?_,hN,hNd⟩
  have hS : DifferentiableAt ℝ β (L.symm 0) := by
    rw [map_zero]
    exact (hβ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hd))).differentiableAt (by simp)
  have hdβ := extDeriv_pullback hS (L.symm.contDiff.contDiffAt (n:=2)) (by simp)
  have hD (x : DarbouxModel n) : fderiv ℝ (L.symm : DarbouxModel n→ActualReebPlaque A) x =
      L.symm.toContinuousLinearMap := (L.symm.toContinuousLinearMap.hasFDerivAt).fderiv
  have hEq : (fun x=>(β (L.symm x)).compContinuousLinearMap
      (fderiv ℝ (L.symm : DarbouxModel n→ActualReebPlaque A) x))=a := by
    funext x
    rw [hD]
    rfl
  rw [hEq,map_zero,hD] at hdβ
  change extDeriv a 0=_
  rw [hdβ]
  apply ContinuousAlternatingMap.ext
  intro v
  have hArgs : v=![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [hArgs,actual_standard_contact_plaque_exterior]
  have he : (fun i : Fin 2=>L.symm (![v 0,v 1] i))=![L.symm (v 0),L.symm (v 1)] := by
    funext i
    fin_cases i <;> rfl
  change B (fun i=>L.symm (![v 0,v 1] i))=_
  rw [he,hL,L.apply_symm_apply,L.apply_symm_apply]

#print axioms actual_model_standardizer_from_dimension
#print axioms exists_actual_contact_plaque_center_standard
end CannasHarness.Smooth.Ch10ActualContactPlaqueCenterStandard

